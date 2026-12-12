//! The D3b product table (spec 2.7): rows X + Y Z = 0 over committed bits, with fixed pair lists.
use crate::error::Reject;
use crate::field::{Ext, K256, bit_table_ext, eq_eval, eq_table};
use crate::layer::{MulCons, ser};
use crate::sumcheck::{Form, Restart, TraceAlloc, prove_masked, verify_masked};
use crate::transcript::{Transcript, label};
use crate::tx_layout::{BASE_IN, BASE_OUT, CARRY_C, CARRY_E, W0, lvl};
use std::sync::OnceLock;

pub const ROW_MUX: usize = 0;
pub const ROW_CIN: usize = 16_384;
pub const ROW_COUT: usize = 16_448;
pub const ROW_FREE: usize = 16_512;
pub const ROW_TOP: usize = 16_576;
pub const ROW_BOTTOM: usize = 16_577;

/// A_X, A_Y, A_Z: (row, w*-position), sorted, no repeated pair.
pub struct Table { pub a: [Vec<(usize, usize)>; 3] }

pub fn table() -> &'static Table {
    static T: OnceLock<Table> = OnceLock::new();
    T.get_or_init(build)
}

/// Bit k of the amounts v_0, v_1 (inputs) and v^out_0, v^out_1.
fn a(i: usize, k: usize) -> usize { W0 + BASE_IN[i] + 1536 + k }
fn o(j: usize, k: usize) -> usize { W0 + BASE_OUT[j] + 256 + k }
/// Carry c_k, e_k (k = 1..=64); c_0 = e_0 = 0 is absent.
fn carry(base: usize, k: usize) -> Option<usize> { (k > 0).then(|| W0 + base + k - 1) }
/// The committed bits of A_k (kind 0) or B_k (kind 1): A_k = a0_k + a1_k + c_k for k < 64, A_64 = c_64.
fn digit(out: bool, k: usize) -> Vec<usize> {
    let (base, bit): (usize, &dyn Fn(usize, usize) -> usize) = if out { (CARRY_E, &o) } else { (CARRY_C, &a) };
    let top = (k < 64).then(|| [bit(0, k), bit(1, k)]).into_iter().flatten();
    top.chain(carry(base, k)).collect()
}

fn build() -> Table {
    let mut t: [Vec<(usize, usize)>; 3] = Default::default();
    let mut row = |r: usize, x: Vec<usize>, y: Vec<usize>, z: Vec<usize>| {
        for (list, bits) in t.iter_mut().zip([x, y, z]) {
            list.extend(bits.into_iter().map(|p| (r, p)));
        }
    };
    for i in 0..2 {
        for k in 0..32 {
            let at = |part: usize| W0 + lvl(i, k, part);
            for x in 0..256 {
                row(ROW_MUX + 8192 * i + 256 * k + x, vec![at(2) + x], vec![W0 + BASE_IN[i] + 1600 + k], vec![at(0) + x, at(1) + x]);
            }
        }
    }
    for k in 0..64 {
        for (r0, out, base) in [(ROW_CIN, false, CARRY_C), (ROW_COUT, true, CARRY_E)] {
            let bit = |s: usize| if out { o(s, k) } else { a(s, k) };
            let x = [Some(bit(0))].into_iter().chain([carry(base, k + 1)]).flatten().collect();
            row(r0 + k, x, vec![bit(0), bit(1)], [Some(bit(0))].into_iter().chain([carry(base, k)]).flatten().collect());
        }
        let x = [digit(false, k + 1), digit(true, k + 1), digit(true, k)].concat();
        row(ROW_FREE + k, x, digit(true, k), digit(false, k));
    }
    row(ROW_TOP, vec![carry(CARRY_E, 64).unwrap()], vec![carry(CARRY_E, 64).unwrap()], vec![carry(CARRY_C, 64).unwrap()]);
    row(ROW_BOTTOM, vec![a(0, 0), a(1, 0), o(0, 0), o(1, 0)], vec![], vec![]);
    t.iter_mut().for_each(|l| l.sort_unstable());
    Table { a: t }
}

/// Rows where b_X, b_Y, b_Z are 1: the fee bits f_k (f_64 = 0).
pub fn b_rows(fee: u64) -> [Vec<usize>; 3] {
    let f = |k: usize| k < 64 && fee >> k & 1 == 1;
    let free = |s: usize| (0..64).filter(move |&k| f(k + s)).map(|k| ROW_FREE + k);
    [free(1).chain(f(0).then_some(ROW_BOTTOM)).collect(), free(0).collect(), free(0).collect()]
}

/// X, Y, Z on the 2^15 rows.
pub fn columns(t: &Table, b: &[Vec<usize>; 3], w_star: &[bool]) -> [Vec<bool>; 3] {
    std::array::from_fn(|p| {
        let mut col = vec![false; 1 << 15];
        b[p].iter().for_each(|&r| col[r] ^= true);
        t.a[p].iter().for_each(|&(r, y)| col[r] ^= w_star[y]);
        col
    })
}

/// Rows with X + Y Z = 1, ascending.
pub fn failing_rows(cols: &[Vec<bool>; 3]) -> Vec<usize> {
    (0..cols[0].len()).filter(|&r| cols[0][r] ^ (cols[1][r] & cols[2][r])).collect()
}

fn eq_row<E: Ext>(r: &[E], row: usize) -> E {
    r.iter().enumerate().fold(E::ONE, |acc, (i, &ri)| acc * if row >> i & 1 == 1 { ri } else { E::ONE + ri })
}

/// b~(r) = sum of eq(r, row).
pub fn b_tilde<E: Ext>(rows: &[usize], r: &[E]) -> E {
    rows.iter().map(|&row| eq_row(r, row)).sum()
}

/// (A_P w*)~(r) = sum over pairs of eq(r, row) w*(y).
pub fn pair_tilde<E: Ext>(pairs: &[(usize, usize)], r: &[E], w_star: &[bool]) -> E {
    let t = eq_table(r);
    pairs.iter().filter(|&&(_, y)| w_star[y]).map(|&(row, _)| t[row]).sum()
}

/// l_p: the product table has 2^15 rows.
const L_P: usize = 15;

/// The product check's messages: the l_p round messages and (m_X, m_Y, m_Z).
#[derive(Clone, Debug, PartialEq)]
pub struct PcMsgs<E: Ext = K256> {
    pub rounds: Vec<[E; 3]>,
    pub vals: [E; 3],
}

/// What the product check hands on: its points, mu_P, the hat claims and (M_P).
#[derive(Clone, Debug)]
pub struct PcOut<E: Ext = K256> {
    pub tau_p: Vec<E>,
    pub r: Vec<E>,
    pub mu_p: E,
    pub hats: [Form<E>; 3],
    pub mul: MulCons<E>,
}

fn pc_round<E: Ext>(tr: &mut Transcript, m: &[E]) -> E {
    tr.absorb(label::PC, &ser(m));
    tr.chal(label::PC_R).ext()
}

fn pc_tables<E: Ext>(tau_p: &[E], cols: &[Vec<bool>; 3]) -> Vec<Vec<E>> {
    std::iter::once(eq_table(tau_p)).chain(cols.iter().map(|c| bit_table_ext(c))).collect()
}

fn pc_combine<E: Ext>(v: &[E]) -> E {
    v[0] * (v[1] + v[2] * v[3])
}

/// Test instrument: the claim the zero-check proves, sum over rows of the protocol's own combine on its own tables.
#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn pc_claim_TEST_ONLY<E: Ext>(tau_p: &[E], cols: &[Vec<bool>; 3]) -> E {
    let tb = pc_tables(tau_p, cols);
    (0..tb[0].len()).fold(E::ZERO, |a, r| a + pc_combine(&tb.iter().map(|t| t[r]).collect::<Vec<_>>()))
}

/// Spec 3.7b, prover side; returns the messages and r'.
pub fn pc_prove<E: Ext>(tr: &mut Transcript, cols: &[Vec<bool>; 3], t: &[E], alloc: &mut TraceAlloc) -> (PcMsgs<E>, Vec<E>) {
    pc_prove_with(tr, cols, t, alloc, false).expect("the honest product check never restarts")
}

/// `pc_prove`; with `delta` (test instruments only, 8.7 item 4) m_X and m_Y carry delta := e / (mu_P (1 + Z~(r'))),
/// e the defect of the final relation, so that (M_P) holds and (PX), (PY) are each false by delta.
/// `Err(Restart)` when that denominator is 0.
pub(crate) fn pc_prove_with<E: Ext>(tr: &mut Transcript, cols: &[Vec<bool>; 3], t: &[E], alloc: &mut TraceAlloc, _delta: bool) -> Result<(PcMsgs<E>, Vec<E>), Restart> {
    let tau_p = tr.chal(label::PC_TAU).exts::<E>(L_P);
    #[cfg(feature = "test-instruments")]
    let first = alloc.clone();
    let out = prove_masked(pc_tables(&tau_p, cols), 3, &pc_combine, t, alloc, &mut |_, m| Ok(pc_round(tr, m)))?;
    #[allow(unused_mut)]
    let mut vals: [E; 3] = std::array::from_fn(|i| out.folded[i + 1] + t[alloc.take() as usize]);
    #[cfg(feature = "test-instruments")]
    if _delta {
        let (mut a, mu) = (first, eq_eval(&tau_p, &out.r));
        let (_, chat) = verify_masked(&Form::constant(E::ZERO), 3, L_P, &out.msgs, &mut a, &mut |i, _| Ok(out.r[i])).expect("the prover's own rounds replay");
        let [x, y, z] = [out.folded[1], out.folded[2], out.folded[3]];
        let d = (chat.eval(t) + mu * (x + y * z)) * (mu * (E::ONE + z)).inv().ok_or(Restart)?;
        vals[0] = vals[0] + d;
        vals[1] = vals[1] + d;
    }
    tr.absorb(label::PC_CLAIMS, &ser(&vals));
    let rounds = out.msgs.iter().map(|m| <[E; 3]>::try_from(m.as_slice()).unwrap()).collect();
    Ok((PcMsgs { rounds, vals }, out.r))
}

/// Spec 3.7b, verifier side; `Err(Length)` on a wrong shape.
pub fn pc_verify<E: Ext>(tr: &mut Transcript, msgs: &PcMsgs<E>, alloc: &mut TraceAlloc) -> Result<PcOut<E>, Reject> {
    let tau_p = tr.chal(label::PC_TAU).exts::<E>(L_P);
    let rounds: Vec<Vec<E>> = msgs.rounds.iter().map(|m| m.to_vec()).collect();
    let (r, chat) = verify_masked(&Form::constant(E::ZERO), 3, L_P, &rounds, alloc, &mut |_, m| Ok(pc_round(tr, m)))?;
    let [x, y, z] = msgs.vals.map(|m| Form::masked(m, alloc.take()));
    tr.absorb(label::PC_CLAIMS, &ser(&msgs.vals));
    let mu_p = eq_eval(&tau_p, &r);
    let mul = MulCons { psi1: y.scale(mu_p), psi2: z.clone(), psi3: chat.add(&x.scale(mu_p)) };
    Ok(PcOut { tau_p, r, mu_p, hats: [x, y, z], mul })
}
