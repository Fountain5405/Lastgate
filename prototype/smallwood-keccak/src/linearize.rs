//! Linearization of the multiplicative constraints and the four LCS constraints (spec 3.11, 3.4).
use crate::error::Reject;
use crate::field::{Ext, I, K, eq_table, lagrange_at};
use crate::layer::{MulCons, ser};
use crate::lcs::{Constraint, trace_pos};
use crate::params::ParamSet;
use crate::poly::{div_rem_k, eval_k, interpolate_k, mul_k};
use crate::ringswitch::RsCons;
use crate::sumcheck::{Form, TraceAlloc};
use crate::transcript::{Transcript, label};

#[derive(Clone, Debug, PartialEq)]
pub struct LinMsgs<E: Ext = K> {
    /// q'_1..q'_m.
    pub q: Vec<E>,
    pub v: E,
}

/// mu_1..mu_n = elem(1..n).
fn nodes<E: Ext>(n: usize) -> Vec<E> {
    (1..=n as u128).map(E::elem).collect()
}

/// Steps 1-5 of 3.11. Panics if a product is false (the remainder is not zero).
pub fn lin_prove<E: Ext>(tr: &mut Transcript, mults: &[MulCons<E>], t: &[E], alloc: &mut TraceAlloc) -> LinMsgs<E> {
    lin_prove_inner(tr, mults, t, alloc, true)
}

/// As `lin_prove`, but a false product is not checked: the remainder is dropped and the verifier's L2 then fails.
#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn lin_prove_unchecked_TEST_ONLY<E: Ext>(tr: &mut Transcript, mults: &[MulCons<E>], t: &[E], alloc: &mut TraceAlloc) -> LinMsgs<E> {
    lin_prove_inner(tr, mults, t, alloc, false)
}

fn lin_prove_inner<E: Ext>(tr: &mut Transcript, mults: &[MulCons<E>], t: &[E], alloc: &mut TraceAlloc, check: bool) -> LinMsgs<E> {
    let m = mults.len();
    let mu = nodes::<E>(m + 1);
    let masks: Vec<E> = (0..=m).map(|_| t[alloc.take() as usize]).collect();
    let vals = |f: fn(&MulCons<E>) -> &Form<E>| -> Vec<E> { mults.iter().map(|c| f(c).eval(t)).collect() };
    let mut y1 = vals(|c| &c.psi1);
    y1.push(masks[m]);
    let (p1, p2, p3) = (interpolate_k(&mu, &y1), interpolate_k(&mu[..m], &vals(|c| &c.psi2)), interpolate_k(&mu[..m], &vals(|c| &c.psi3)));
    let mut num = mul_k(&p1, &p2);
    for (n, c) in num.iter_mut().zip(&p3) {
        *n += *c;
    }
    let z = mu[..m].iter().fold(vec![E::ONE], |a, &x| mul_k(&a, &[x, E::ONE]));
    let (q, rem) = div_rem_k(&num, &z);
    assert!(!check || rem.iter().all(|&c| c == E::ZERO), "false product");
    let q: Vec<E> = (0..m).map(|i| eval_k(&q, mu[i]) + masks[i]).collect();
    tr.absorb(label::LIN_Q, &ser(&q));
    let r = tr.chal(label::LIN_R).ext_not_node::<E>(m);
    let v = eval_k(&p1, r);
    tr.absorb(label::LIN_V, &ser(&[v]));
    LinMsgs { q, v }
}

/// Returns [L1, L2] = [Psi1 + v, v Psi2 + Psi3 + Zl Psi4]; each must be 0 at t.
pub fn lin_verify<E: Ext>(tr: &mut Transcript, mults: &[MulCons<E>], msgs: &LinMsgs<E>, alloc: &mut TraceAlloc) -> Result<[Form<E>; 2], Reject> {
    let m = mults.len();
    if msgs.q.len() != m {
        return Err(Reject::Length);
    }
    let q_idx: Vec<u32> = (0..m).map(|_| alloc.take()).collect();
    tr.absorb(label::LIN_Q, &ser(&msgs.q));
    let r = tr.chal(label::LIN_R).ext_not_node::<E>(m);
    tr.absorb(label::LIN_V, &ser(&[msgs.v]));
    let u_last = alloc.take();
    let mu = nodes::<E>(m + 1);
    let (lam, lam1) = (lagrange_at(&mu, r), lagrange_at(&mu[..m], r));
    let zl = mu[..m].iter().fold(E::ONE, |a, &x| a * (r + x));
    let sum = |f: &dyn Fn(usize) -> Form<E>| (0..m).fold(Form::default(), |a, i| a.add(&f(i)));
    let psi1 = sum(&|i| mults[i].psi1.scale(lam[i])).add(&Form::masked(E::ZERO, u_last).scale(lam[m]));
    let psi2 = sum(&|i| mults[i].psi2.scale(lam1[i]));
    let psi3 = sum(&|i| mults[i].psi3.scale(lam1[i]));
    let psi4 = sum(&|i| Form::masked(msgs.q[i], q_idx[i]).scale(lam1[i]));
    Ok([psi1.add(&Form::constant(msgs.v)), psi2.scale(msgs.v).add(&psi3).add(&psi4.scale(zl))])
}

/// A form equal to 0 as the constraint sum c_k u[pos] = rhs; `head` are extra coefficients at x < omega_I.
fn constraint<E: Ext>(ps: &ParamSet, f: &Form<E>, head: Vec<(usize, E)>) -> Constraint<E> {
    let mut coeffs = head;
    for &(k, psi) in &f.terms {
        coeffs.extend((0..E::ETA).map(|a| (trace_pos(ps, k as usize, a), psi * E::beta(a))));
    }
    coeffs.retain(|&(_, c)| c != E::ZERO);
    Constraint { coeffs, rhs: f.c }
}

/// E_fin, RS, L1, L2 (3.11); characteristic 2, so the right-hand side is the constant c0 of the form.
pub fn lcs_statement<E: Ext>(ps: &ParamSet, rs: &RsCons<E>, lin: &[Form<E>; 2]) -> [Constraint<E>; 4] {
    assert!(ps.field_ok::<E>(), "challenge field does not match the mode");
    let head = eq_table(&rs.rho_rs).into_iter().take(ps.shape.omega_i).enumerate().map(|(x, e)| (x, rs.lam * e)).collect();
    [constraint(ps, &rs.chat4, head), constraint(ps, &rs.rs, vec![]), constraint(ps, &lin[0], vec![]), constraint(ps, &lin[1], vec![])]
}

/// u of 3.4: the packed witness, then the ETA coordinates of every trace element.
pub fn build_u<E: Ext>(ps: &ParamSet, w_packed: &[I], t: &[E]) -> Vec<I> {
    assert!(ps.field_ok::<E>(), "challenge field does not match the mode");
    assert_eq!((w_packed.len(), t.len()), (ps.shape.omega_i, ps.shape.tau_prime));
    let mut u = w_packed.to_vec();
    u.extend(t.iter().flat_map(|x| (0..E::ETA).map(|a| x.coord(a))));
    u
}
