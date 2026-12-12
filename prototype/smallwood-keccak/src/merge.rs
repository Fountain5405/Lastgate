//! Merged witness claim with hiding rejection on the tail challenges (spec 3.9, 4.2 steps 12-14b).
//! Rounds 1..4 (the bits of v in y = 16x + v) are the head.
use crate::error::Reject;
use crate::field::{Ext, K, bit_table_ext, eq_table, rank_f2_ext};
use crate::layer::{LayersOut, Points, ser};
use crate::layout::{AffineMaps, Public, PublicParts, Side, parts_tilde};
use crate::params::{HEAD, L_P, LX, Shape};
use crate::product::{PcOut, Table, b_tilde};
use crate::sumcheck::{Form, Restart, TraceAlloc, prove_masked, verify_masked};
use crate::transcript::{Transcript, label};

/// chi_x(r_1..r_i) = prod_j (x_j r_j + (1 + x_j)(1 + r_j)) for x < 2^i, x_j = bit j-1 of x: the table eq(r, .).
pub fn chi_vectors<E: Ext>(r: &[E]) -> Vec<E> {
    eq_table(r)
}

/// The acceptance predicate of 3.9 for candidate `cand` after the accepted `prefix` (i = prefix.len() + 1).
pub fn tail_accepts<E: Ext>(prefix: &[E], cand: E) -> bool {
    let i = prefix.len() + 1;
    if i > E::SIGMA as usize {
        return cand != E::ONE;
    }
    let r: Vec<E> = prefix.iter().copied().chain([cand]).collect();
    rank_f2_ext(&chi_vectors(&r)) == 1 << i
}

/// The (skip+1)-th accepted candidate among CHALC(MG_T, 0..=255).
fn find_nth<E: Ext>(tr: &Transcript, prefix: &[E], skip: usize) -> Option<(u8, E)> {
    (0..=255u8)
        .filter_map(|c| {
            let r = tr.chalc(c).ext::<E>();
            tail_accepts(prefix, r).then_some((c, r))
        })
        .nth(skip)
}

/// Smallest accepted counter and its candidate; None after 256 rejections.
pub fn find_counter(tr: &Transcript, prefix: &[K]) -> Option<(u8, K)> {
    find_nth(tr, prefix, 0)
}

/// `find_counter` over any challenge field (`find_counter` stays K-typed for D3a's call sites).
pub fn find_counter_ext<E: Ext>(tr: &Transcript, prefix: &[E]) -> Option<(u8, E)> {
    find_nth(tr, prefix, 0)
}

fn check_nth<E: Ext>(tr: &Transcript, prefix: &[E], ctr: u8, skip: usize) -> Result<E, Reject> {
    match find_nth(tr, prefix, skip) {
        Some((c, r)) if c == ctr => Ok(r),
        _ => Err(Reject::Counter),
    }
}

/// Ok(candidate) iff `ctr` is accepted and every smaller counter is rejected.
pub fn check_counter(tr: &Transcript, prefix: &[K], ctr: u8) -> Result<K, Reject> {
    check_nth(tr, prefix, ctr, 0)
}

/// `check_counter` over any challenge field.
pub fn check_counter_ext<E: Ext>(tr: &Transcript, prefix: &[E], ctr: u8) -> Result<E, Reject> {
    check_nth(tr, prefix, ctr, 0)
}

#[derive(Clone, Debug, PartialEq)]
pub struct MergeMsgs<E: Ext = K> {
    pub rounds: Vec<[E; 2]>,
    pub ctrs: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct MergeOut<E: Ext = K> {
    pub rho_w: Vec<E>,
    pub chat3: Form<E>,
    pub a_tilde: E,
    /// The merge gammas, CHAL(MERGE_GAMMA), one per claim.
    pub gammas: Vec<E>,
}

/// weight * sum_{(p, y) in pairs} eq(point, p) w*(y) = value(t), with
/// eq(point, p) = eq(point[..low_bits], p mod 2^low_bits) eq(point[low_bits..], p >> low_bits).
#[derive(Clone, Debug)]
pub struct MergeClaim<'a, E: Ext = K> {
    pub weight: E,
    pub point: &'a [E],
    pub low_bits: u32,
    pub pairs: &'a [(usize, usize)],
    pub value: Form<E>,
}

/// Test hooks; `second_accepted_in` is the 1-based tail round that takes the second accepted candidate.
#[derive(Clone, Debug, Default)]
pub struct MergeOpts {
    #[cfg(feature = "test-instruments")]
    pub second_accepted_in: Option<usize>,
    #[cfg(feature = "test-instruments")]
    pub skip_mg_ctr: bool,
    #[cfg(feature = "test-instruments")]
    pub reject_all: bool,
    /// Verifier side: take every counter as given (no minimality check), for transcript replays.
    #[cfg(feature = "test-instruments")]
    pub trust_ctrs: bool,
}

impl MergeOpts {
    fn skip(&self, tail_round: usize) -> usize {
        #[cfg(feature = "test-instruments")]
        if self.second_accepted_in == Some(tail_round) {
            return 1;
        }
        let _ = tail_round;
        0
    }

    fn absorb_ctr(&self) -> bool {
        #[cfg(feature = "test-instruments")]
        return !self.skip_mg_ctr;
        #[cfg(not(feature = "test-instruments"))]
        true
    }

    fn trust_ctrs(&self) -> bool {
        #[cfg(feature = "test-instruments")]
        return self.trust_ctrs;
        #[cfg(not(feature = "test-instruments"))]
        false
    }

    fn reject_all(&self) -> bool {
        #[cfg(feature = "test-instruments")]
        return self.reject_all;
        #[cfg(not(feature = "test-instruments"))]
        false
    }
}

/// a(y) of 3.9 step 2 over y < 2^l_w: sum_c gamma_c weight_c sum_{(p, y)} eq(point_c, p).
pub fn a_table_claims<E: Ext>(l_w: u32, gammas: &[E], claims: &[MergeClaim<E>]) -> Vec<E> {
    assert_eq!(gammas.len(), claims.len());
    let mut a = vec![E::ZERO; 1 << l_w];
    for (&g, c) in gammas.iter().zip(claims) {
        let low = c.low_bits as usize;
        let (ex, ez) = (eq_table(&c.point[..low]), eq_table(&c.point[low..]));
        let gw = g * c.weight;
        for &(p, y) in c.pairs {
            a[y] = a[y] + gw * ex[p & ((1 << low) - 1)] * ez[p >> low];
        }
    }
    a
}

/// atilde(rho_w) of 3.9 step 5: eq(rho_w, 16x + v) = eq(rho_head, v) eq(rho_tail, x), factorised per claim; O(sum of |pairs|).
pub fn a_tilde_claims<E: Ext>(gammas: &[E], claims: &[MergeClaim<E>], rho_w: &[E]) -> E {
    assert_eq!(gammas.len(), claims.len());
    let (eh, et) = (eq_table(&rho_w[..HEAD]), eq_table(&rho_w[HEAD..]));
    gammas.iter().zip(claims).fold(E::ZERO, |acc, (&g, c)| {
        let low = c.low_bits as usize;
        let (ex, ez) = (eq_table(&c.point[..low]), eq_table(&c.point[low..]));
        let sum = c.pairs.iter().fold(E::ZERO, |a, &(p, y)| a + ex[p & ((1 << low) - 1)] * ez[p >> low] * eh[y & 15] * et[y >> HEAD]);
        acc + g * c.weight * sum
    })
}

/// The two claims of D3a 3.9 on V_D (Out) and V_0 (In) with the given values.
fn d3a_claims_with<'a, E: Ext>(maps: &'a AffineMaps, pts: &'a Points<E>, values: [Form<E>; 2]) -> [MergeClaim<'a, E>; 2] {
    let [v_out, v_in] = values;
    [
        MergeClaim { weight: E::ONE, point: &pts.rho_d, low_bits: LX, pairs: &maps.a_out, value: v_out },
        MergeClaim { weight: pts.lam_0, point: &pts.rho_0, low_bits: LX, pairs: &maps.a_in, value: v_in },
    ]
}

/// (Out), (In) of D3a 3.9: psi_d + b_out~(rho_d) and psi_0 + lam_0 b_in~(rho_0).
pub fn d3a_claims<'a, E: Ext>(sh: &Shape, maps: &'a AffineMaps, parts: &PublicParts, lay: &'a LayersOut<E>) -> [MergeClaim<'a, E>; 2] {
    let pts = &lay.points;
    let out = lay.psi_d.add(&Form::constant(parts_tilde(sh, parts, Side::Out, &pts.rho_d)));
    let inn = lay.psi_0.add(&Form::constant(pts.lam_0 * parts_tilde(sh, parts, Side::In, &pts.rho_0)));
    d3a_claims_with(maps, pts, [out, inn])
}

/// The five claims of D3b 3.9 steps 2-3, in gamma order: (Out), (In), (PX), (PY), (PZ). The one builder for prover and verifier.
pub fn tx_claims<'a, E: Ext>(
    sh: &Shape,
    maps: &'a AffineMaps,
    table: &'a Table,
    parts: &PublicParts,
    b: &[Vec<usize>; 3],
    lay: &'a LayersOut<E>,
    pc: &'a PcOut<E>,
) -> [MergeClaim<'a, E>; 5] {
    let [out, inn] = d3a_claims(sh, maps, parts, lay);
    let prod = |i: usize| MergeClaim {
        weight: E::ONE,
        point: &pc.r,
        low_bits: L_P,
        pairs: &table.a[i],
        value: pc.hats[i].add(&Form::constant(b_tilde(&b[i], &pc.r))),
    };
    [out, inn, prod(0), prod(1), prod(2)]
}

/// a(y) of 3.9 step 2 over y < 2^l_w.
pub fn a_table<E: Ext>(sh: &Shape, maps: &AffineMaps, gamma: [E; 2], pts: &Points<E>) -> Vec<E> {
    a_table_claims(sh.l_w, &gamma, &d3a_claims_with(maps, pts, Default::default()))
}

pub fn a_tilde<E: Ext>(sh: &Shape, maps: &AffineMaps, gamma: [E; 2], pts: &Points<E>, rho_w: &[E]) -> E {
    assert_eq!(rho_w.len(), sh.l_w as usize);
    a_tilde_claims(&gamma, &d3a_claims_with(maps, pts, Default::default()), rho_w)
}

/// Prover side over a list of claims (values unused); returns the messages and rho_w. `Restart` when a tail round finds no accepted counter.
#[allow(clippy::too_many_arguments)]
pub fn merge_prove_claims<E: Ext>(
    tr: &mut Transcript,
    l_w: u32,
    claims: &[MergeClaim<E>],
    w_star: &[bool],
    t: &[E],
    alloc: &mut TraceAlloc,
    opts: &MergeOpts,
) -> Result<(MergeMsgs<E>, Vec<E>), Restart> {
    let g = tr.chal(label::MERGE_GAMMA).exts::<E>(claims.len());
    let a = a_table_claims(l_w, &g, claims);
    let (mut tail, mut ctrs) = (Vec::new(), Vec::new());
    let out = prove_masked(vec![a, bit_table_ext(w_star)], 2, &|v| v[0] * v[1], t, alloc, &mut |i, m| {
        tr.absorb(label::MG, &ser(m));
        if i < HEAD {
            return Ok(tr.chal(label::MG_R).ext());
        }
        // `reject_all` runs the whole search and skips past all 256 candidates, so it ends in None as a real failure does.
        let skip = if opts.reject_all() { 256 } else { opts.skip(i - HEAD + 1) };
        let found = find_nth(tr, &tail, skip);
        let (c, r) = found.ok_or(Restart)?;
        tail.push(r);
        ctrs.push(c);
        if opts.absorb_ctr() {
            tr.absorb(label::MG_CTR, &[c]);
        }
        Ok(r)
    })?;
    let rounds = out.msgs.iter().map(|m| [m[0], m[1]]).collect();
    Ok((MergeMsgs { rounds, ctrs }, out.r))
}

/// Prover side of D3a.
#[allow(clippy::too_many_arguments)]
pub fn merge_prove<E: Ext>(
    tr: &mut Transcript,
    sh: &Shape,
    maps: &AffineMaps,
    pts: &Points<E>,
    w_star: &[bool],
    t: &[E],
    alloc: &mut TraceAlloc,
    opts: &MergeOpts,
) -> Result<(MergeMsgs<E>, Vec<E>), Restart> {
    merge_prove_claims(tr, sh.l_w, &d3a_claims_with(maps, pts, Default::default()), w_star, t, alloc, opts)
}

/// Verifier side over a list of claims: replays the rounds, enforces counter minimality, returns the remaining claim.
#[allow(clippy::too_many_arguments)]
pub fn merge_verify_claims<E: Ext>(
    tr: &mut Transcript,
    l_w: u32,
    l_star: u32,
    claims: &[MergeClaim<E>],
    msgs: &MergeMsgs<E>,
    alloc: &mut TraceAlloc,
    opts: &MergeOpts,
) -> Result<MergeOut<E>, Reject> {
    if msgs.ctrs.len() != l_star as usize {
        return Err(Reject::Length);
    }
    let g = tr.chal(label::MERGE_GAMMA).exts::<E>(claims.len());
    let chat = g.iter().zip(claims).fold(Form::default(), |a, (&g, c)| a.add(&c.value.scale(g)));
    let rounds: Vec<Vec<E>> = msgs.rounds.iter().map(|m| m.to_vec()).collect();
    let mut tail = Vec::new();
    let (rho_w, chat3) = verify_masked(&chat, 2, l_w as usize, &rounds, alloc, &mut |i, m| {
        tr.absorb(label::MG, &ser(m));
        if i < HEAD {
            return Ok(tr.chal(label::MG_R).ext());
        }
        let c = *msgs.ctrs.get(i - HEAD).ok_or(Reject::Length)?;
        let r = if opts.trust_ctrs() { tr.chalc(c).ext() } else { check_nth(tr, &tail, c, opts.skip(i - HEAD + 1))? };
        tail.push(r);
        if opts.absorb_ctr() {
            tr.absorb(label::MG_CTR, &[c]);
        }
        Ok(r)
    })?;
    let a_tilde = a_tilde_claims(&g, claims, &rho_w);
    Ok(MergeOut { rho_w, chat3, a_tilde, gammas: g })
}

/// Verifier side of D3a: the claims of `d3a_claims` with the parts of `public`.
#[allow(clippy::too_many_arguments)]
pub fn merge_verify<E: Ext>(
    tr: &mut Transcript,
    sh: &Shape,
    public: &Public,
    maps: &AffineMaps,
    lay: &LayersOut<E>,
    msgs: &MergeMsgs<E>,
    alloc: &mut TraceAlloc,
    opts: &MergeOpts,
) -> Result<MergeOut<E>, Reject> {
    let claims = d3a_claims(sh, maps, &PublicParts::d3a(public), lay);
    merge_verify_claims(tr, sh.l_w, sh.l_star, &claims, msgs, alloc, opts)
}
