//! Zero-knowledge three-field ring switching (spec 3.10); no division by Lam, no abort.
//! It works on the merge's tail point: the first 4 merge rounds (the bits of v in y = 16x + v) are the head and are excluded.
use crate::error::Reject;
use crate::field::{Ext, I, K, eq_table};
use crate::layer::ser;
use crate::params::{HEAD, Shape};
use crate::sumcheck::{Form, TraceAlloc, prove_masked, verify_masked};
use crate::transcript::{Transcript, label};

#[derive(Clone, Debug, PartialEq)]
pub struct RsMsgs<E: Ext = K> {
    pub s_hat: [E; 16],
    pub rounds: Vec<[E; 2]>,
}

#[derive(Clone, Debug)]
pub struct RsCons<E: Ext = K> {
    /// RS: rs(t) = 0.
    pub rs: Form<E>,
    pub lam: E,
    pub rho_rs: Vec<E>,
    /// E_fin: lam w_packed~(rho_rs) + chat4(t) = 0.
    pub chat4: Form<E>,
}

/// s_hat_v = wtilde*(v, rho_tail) = sum_x eq(rho_tail, x) w*[16x + v].
pub fn s_hat<E: Ext>(w_star: &[bool], l_star: u32, rho_tail: &[E]) -> [E; 16] {
    assert_eq!(rho_tail.len(), l_star as usize);
    assert_eq!(w_star.len(), 16 << l_star);
    let e = eq_table(rho_tail);
    std::array::from_fn(|v| e.iter().enumerate().filter(|&(x, _)| w_star[16 * x + v]).fold(E::ZERO, |a, (_, &y)| a + y))
}

/// sshat_u = elem(sum_v (bit u of s_hat_v) 2^v), u < 2^KAPPA.
pub fn sshat<E: Ext>(s_hat: &[E; 16]) -> Vec<I> {
    (0..1usize << E::KAPPA).map(|u| I(s_hat.iter().enumerate().fold(0u16, |a, (v, s)| a | (s.bit(u) as u16) << v))).collect()
}

/// h(x) = sum_{u : bit u of eq(rho_tail, x) = 1} eq(u, r'') for x < 2^l*; r'' has KAPPA entries.
pub fn h_table<E: Ext>(rho_tail: &[E], r2: &[E]) -> Vec<E> {
    assert_eq!(r2.len(), E::KAPPA as usize);
    let (eu, ex) = (eq_table(r2), eq_table(rho_tail));
    ex.iter().map(|e| (0..1usize << E::KAPPA).filter(|&u| e.bit(u)).fold(E::ZERO, |a, u| a + eu[u])).collect()
}

/// Lam = htilde(rho_rs).
pub fn lam_rs<E: Ext>(rho_tail: &[E], r2: &[E], rho_rs: &[E]) -> E {
    h_table(rho_tail, r2).iter().zip(eq_table(rho_rs)).fold(E::ZERO, |a, (&h, e)| a + h * e)
}

fn rs_round<E: Ext>(tr: &mut Transcript, m: &[E]) -> E {
    tr.absorb(label::RSC, &ser(m));
    tr.chal(label::RSC_R).ext()
}

/// Steps 1, 4, 6 (prover side); the trace masks of the l* rounds are taken from `alloc`.
pub fn rs_prove<E: Ext>(tr: &mut Transcript, sh: &Shape, w_star: &[bool], w_packed: &[I], rho_tail: &[E], t: &[E], alloc: &mut TraceAlloc) -> RsMsgs<E> {
    let s = s_hat(w_star, sh.l_star, rho_tail);
    tr.absorb(label::RS_S, &ser(&s));
    let r2 = tr.chal(label::RS_R2).exts::<E>(E::KAPPA as usize);
    let mut packed: Vec<E> = w_packed.iter().map(|&x| E::from_i(x)).collect();
    packed.resize(1 << sh.l_star, E::ZERO);
    let out = prove_masked(vec![h_table(rho_tail, &r2), packed], 2, &|v| v[0] * v[1], t, alloc, &mut |_, m| Ok(rs_round(tr, m)))
        .unwrap_or_else(|_| unreachable!("the ring-switching rounds never restart"));
    RsMsgs { s_hat: s, rounds: out.msgs.iter().map(|m| [m[0], m[1]]).collect() }
}

/// Steps 2-7 (verifier side): RS and E_fin as linear constraints on t.
pub fn rs_verify<E: Ext>(tr: &mut Transcript, sh: &Shape, msgs: &RsMsgs<E>, a_tilde: E, chat3: &Form<E>, rho_w: &[E], alloc: &mut TraceAlloc) -> Result<RsCons<E>, Reject> {
    if rho_w.len() != sh.l_w as usize {
        return Err(Reject::Length);
    }
    let (rho_head, rho_tail) = rho_w.split_at(HEAD);
    tr.absorb(label::RS_S, &ser(&msgs.s_hat));
    let s = eq_table(rho_head).iter().zip(&msgs.s_hat).fold(E::ZERO, |a, (&e, &x)| a + e * x);
    let rs = chat3.add(&Form::constant(a_tilde * s));
    let r2 = tr.chal(label::RS_R2).exts::<E>(E::KAPPA as usize);
    let chat = eq_table(&r2).iter().zip(sshat(&msgs.s_hat)).fold(E::ZERO, |a, (&e, x)| a + <E as Ext>::mul_i(e, x));
    let rounds: Vec<Vec<E>> = msgs.rounds.iter().map(|m| m.to_vec()).collect();
    let (rho_rs, chat4) = verify_masked(&Form::constant(chat), 2, sh.l_star as usize, &rounds, alloc, &mut |_, m| Ok(rs_round(tr, m)))?;
    let lam = lam_rs(rho_tail, &r2, &rho_rs);
    Ok(RsCons { rs, lam, rho_rs, chat4 })
}
