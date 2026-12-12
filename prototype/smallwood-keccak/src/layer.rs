//! Keccak layer protocol, output and input claims (spec 3.7, 3.8, 4.2 steps 4-11, 6.3 (a)-(d)).
//! Layers are processed j = D-1 down to 0; `LayerMsgs` and `MulCons` are in that order (i = D - j).
use crate::error::Reject;
use crate::field::{Ext, K, bit_table_ext, eq_eval, eq_table};
use crate::keccak::{a_tilde_eval, a_tilde_tables, matrices};
use crate::layout::{c_tilde, sel};
use crate::params::{LX, SLOT_X, Shape, Variant};
use crate::sumcheck::{Form, TraceAlloc, prove_masked, verify_masked};
use crate::transcript::{Transcript, label};

/// lam sum_b W(b) V(b) = psi(t).
#[derive(Clone, Debug)]
pub struct Claim<E: Ext = K> {
    pub lam: E,
    pub rho: Vec<E>,
    pub psi: Form<E>,
}

/// Level-1 rounds, (m_O, m_L, m_R), level-2 rounds.
#[derive(Clone, Debug, PartialEq)]
pub struct LayerMsgs<E: Ext = K> {
    pub l1: Vec<[E; 3]>,
    pub vals: [E; 3],
    pub l2: Vec<[E; 2]>,
}

/// (M_j): psi1 psi2 = psi3.
#[derive(Clone, Debug)]
pub struct MulCons<E: Ext = K> {
    pub psi1: Form<E>,
    pub psi2: Form<E>,
    pub psi3: Form<E>,
}

#[derive(Clone, Debug)]
pub struct Points<E: Ext = K> {
    pub rho_d: Vec<E>,
    pub rho_0: Vec<E>,
    pub lam_0: E,
}

#[derive(Clone, Debug)]
pub struct LayersOut<E: Ext = K> {
    pub points: Points<E>,
    pub psi_d: Form<E>,
    pub psi_0: Form<E>,
    pub mults: Vec<MulCons<E>>,
}

/// Wtilde_D(r) of 3.7 step 4 (z-free: eq(rho_d, r) + the Sel = 0 slots; z-committed: eq(rho_d, r)).
/// Both points have length 11 + l_Z.
pub fn w_top_tilde<E: Ext>(sh: &Shape, rho_d: &[E], r: &[E]) -> E {
    let base = eq_eval(rho_d, r);
    if sh.variant == Variant::ZCommitted {
        return base;
    }
    let (lx, lg) = (LX as usize, sh.l_g as usize);
    let (ea, eb) = (eq_table(&rho_d[..lx]), eq_table(&r[..lx]));
    let e_u = (256..1600).fold(E::ZERO, |a, x| a + ea[x] * eb[x]);
    let top: Vec<E> = (0..lg).map(|i| if (sh.phi - 1) >> i & 1 == 1 { E::ONE } else { E::ZERO }).collect();
    base + e_u
        * eq_eval(&rho_d[lx..lx + lg], &top)
        * eq_eval(&r[lx..lx + lg], &top)
        * eq_eval(&rho_d[lx + lg..], &r[lx + lg..])
}

/// a_j of 3.7 step 7.
pub fn a_combo<E: Ext>(alpha: &[E; 3], rx: &[E], ry: &[E]) -> E {
    let m = matrices();
    [&m.off, &m.left, &m.right].iter().zip(alpha).fold(E::ZERO, |a, (s, &al)| a + al * a_tilde_eval(s, rx, ry))
}

pub(crate) fn ser<E: Ext>(ms: &[E]) -> Vec<u8> {
    let mut b = Vec::new();
    ms.iter().for_each(|&m| m.ser(&mut b));
    b
}

fn l1_round<E: Ext>(tr: &mut Transcript, m: &[E]) -> E {
    tr.absorb(label::L1, &ser(m));
    tr.chal(label::L1_R).ext()
}

fn l2_round<E: Ext>(tr: &mut Transcript, m: &[E]) -> E {
    tr.absorb(label::L2, &ser(m));
    tr.chal(label::L2_R).ext()
}

/// Steps 8-9: absorb m_O, m_L, m_R, then alpha_1..3.
fn alphas<E: Ext>(tr: &mut Transcript, vals: &[E; 3]) -> [E; 3] {
    tr.absorb(label::L1_CLAIMS, &ser(vals));
    let a = tr.chal(label::L2_ALPHA).exts::<E>(3);
    [a[0], a[1], a[2]]
}

/// Slot tables off_j, left_j, right_j = A V_j (x < 1600; g, k pass through).
fn apply_tables<E: Ext>(v: &[bool]) -> [Vec<E>; 3] {
    let m = matrices();
    [&m.off, &m.left, &m.right].map(|a| {
        let mut out = vec![false; v.len()];
        for base in (0..v.len()).step_by(SLOT_X) {
            for (x, row) in a.rows.iter().enumerate().take(1600) {
                out[base + x] = row.iter().fold(false, |s, &y| s ^ v[base + y as usize]);
            }
        }
        bit_table_ext(&out)
    })
}

/// One layer, prover side (3.7 steps 1-7). `lam`, `rho` is the claim on V_{j+1}.
#[allow(clippy::too_many_arguments)]
pub fn layer_prove<E: Ext>(
    tr: &mut Transcript,
    sh: &Shape,
    j: usize,
    v_j: &[bool],
    lam: E,
    rho: &[E],
    t: &[E],
    alloc: &mut TraceAlloc,
) -> (LayerMsgs<E>, E, Vec<E>) {
    let lx = LX as usize;
    let eq = eq_table(rho);
    let top = j + 1 == sh.d;
    let w: Vec<E> = (0..eq.len()).map(|b| if top && !sel(sh, b) { E::ZERO } else { lam * eq[b] }).collect();
    let [off, left, right] = apply_tables(v_j);
    let combine = |v: &[E]| v[0] * (v[1] + v[3] + v[2] * v[3]);
    let p1 = prove_masked(vec![w, off, left, right], 3, &combine, t, alloc, &mut |_, m| Ok(l1_round(tr, m)))
        .expect("layer rounds never restart");
    let vals: [E; 3] = std::array::from_fn(|i| p1.folded[i + 1] + t[alloc.take() as usize]);
    let al = alphas(tr, &vals);
    let (rx, rz) = p1.r.split_at(lx);
    let a_tabs = a_tilde_tables(rx);
    let a_sum: Vec<E> = (0..SLOT_X).map(|y| (0..3).fold(E::ZERO, |s, i| s + al[i] * a_tabs[i][y])).collect();
    let ez = eq_table(rz);
    let v_tab: Vec<E> = (0..SLOT_X)
        .map(|y| ez.iter().enumerate().filter(|&(z, _)| v_j[y + SLOT_X * z]).fold(E::ZERO, |s, (_, &e)| s + e))
        .collect();
    let p2 = prove_masked(vec![a_sum, v_tab], 2, &|v| v[0] * v[1], t, alloc, &mut |_, m| Ok(l2_round(tr, m)))
        .expect("layer rounds never restart");
    let msgs = LayerMsgs {
        l1: p1.msgs.iter().map(|m| <[E; 3]>::try_from(m.as_slice()).unwrap()).collect(),
        vals,
        l2: p2.msgs.iter().map(|m| <[E; 2]>::try_from(m.as_slice()).unwrap()).collect(),
    };
    let rho_j = p2.r.iter().chain(rz).copied().collect();
    (msgs, p2.folded[0], rho_j)
}

/// One layer, verifier side: the claim on V_j and the product constraint (M_j). Never inverts lam or a_j.
pub fn layer_verify<E: Ext>(
    tr: &mut Transcript,
    sh: &Shape,
    j: usize,
    claim: &Claim<E>,
    msgs: &LayerMsgs<E>,
    alloc: &mut TraceAlloc,
) -> Result<(Claim<E>, MulCons<E>), Reject> {
    let (lx, ls) = (LX as usize, sh.l_slots() as usize);
    if j >= sh.d || claim.rho.len() != ls {
        return Err(Reject::Length);
    }
    let chat0 = claim.psi.add(&Form::constant(claim.lam * c_tilde(sh, j, &claim.rho)));
    let l1: Vec<Vec<E>> = msgs.l1.iter().map(|m| m.to_vec()).collect();
    let (rp, chat1) = verify_masked(&chat0, 3, ls, &l1, alloc, &mut |_, m| Ok(l1_round(tr, m)))?;
    let [o, l, r] = msgs.vals.map(|m| Form::masked(m, alloc.take()));
    let w = if j + 1 == sh.d { w_top_tilde(sh, &claim.rho, &rp) } else { eq_eval(&claim.rho, &rp) };
    let mu = claim.lam * w;
    let mul = MulCons { psi1: l.scale(mu), psi2: r.clone(), psi3: chat1.add(&o.scale(mu)).add(&r.scale(mu)) };
    let al = alphas(tr, &msgs.vals);
    let chat = o.scale(al[0]).add(&l.scale(al[1])).add(&r.scale(al[2]));
    let l2: Vec<Vec<E>> = msgs.l2.iter().map(|m| m.to_vec()).collect();
    let (rpp, chat2) = verify_masked(&chat, 2, lx, &l2, alloc, &mut |_, m| Ok(l2_round(tr, m)))?;
    let lam_j = a_combo(&al, &rp[..lx], &rpp);
    let rho_j = rpp.iter().chain(&rp[lx..]).copied().collect();
    Ok((Claim { lam: lam_j, rho: rho_j, psi: chat2 }, mul))
}

/// 3.8 and 3.7 for j = D-1..0; `layers` is V_0..V_D. Returns (m_out, messages, points).
pub fn layers_prove<E: Ext>(
    tr: &mut Transcript,
    sh: &Shape,
    layers: &[Vec<bool>],
    t: &[E],
    alloc: &mut TraceAlloc,
) -> (E, Vec<LayerMsgs<E>>, Points<E>) {
    let rho_d = tr.chal(label::OUT_PT).exts::<E>(sh.l_slots() as usize);
    let eq = eq_table(&rho_d);
    let top = &layers[sh.d];
    let sel_v = (0..eq.len()).filter(|&b| top[b] && sel(sh, b)).fold(E::ZERO, |a, b| a + eq[b]);
    let m_out = sel_v + t[alloc.take() as usize];
    tr.absorb(label::OUT, &ser(&[m_out]));
    let (mut lam, mut rho, mut all) = (E::ONE, rho_d.clone(), Vec::new());
    for j in (0..sh.d).rev() {
        let (msgs, lam_j, rho_j) = layer_prove(tr, sh, j, &layers[j], lam, &rho, t, alloc);
        all.push(msgs);
        (lam, rho) = (lam_j, rho_j);
    }
    (m_out, all, Points { rho_d, rho_0: rho, lam_0: lam })
}

pub fn layers_verify<E: Ext>(
    tr: &mut Transcript,
    sh: &Shape,
    m_out: E,
    msgs: &[LayerMsgs<E>],
    alloc: &mut TraceAlloc,
) -> Result<LayersOut<E>, Reject> {
    if msgs.len() != sh.d {
        return Err(Reject::Length);
    }
    let rho_d = tr.chal(label::OUT_PT).exts::<E>(sh.l_slots() as usize);
    let psi_d = Form::masked(m_out, alloc.take());
    tr.absorb(label::OUT, &ser(&[m_out]));
    let mut claim = Claim { lam: E::ONE, rho: rho_d.clone(), psi: psi_d.clone() };
    let mut mults = Vec::with_capacity(sh.d);
    for (j, m) in (0..sh.d).rev().zip(msgs) {
        let (next, mul) = layer_verify(tr, sh, j, &claim, m, alloc)?;
        claim = next;
        mults.push(mul);
    }
    Ok(LayersOut { points: Points { rho_d, rho_0: claim.rho, lam_0: claim.lam }, psi_d, psi_0: claim.psi, mults })
}
