mod common;
use common::{Rng, honest_run, kat_public, mle, p1};
use smallwood_keccak::error::Reject;
use smallwood_keccak::field::*;
use smallwood_keccak::layer::MulCons;
use smallwood_keccak::layout::pack;
use smallwood_keccak::lcs::{Constraint, trace_pos};
use smallwood_keccak::linearize::*;
use smallwood_keccak::params::Variant;
use smallwood_keccak::ringswitch::{RsCons, rs_prove, rs_verify};
use smallwood_keccak::sumcheck::{Form, TraceAlloc};
use smallwood_keccak::transcript::Transcript;

/// Number of trace entries the forms of `synthetic` may use; the masks follow.
const BASE: usize = 30;

fn rand_form(rng: &mut Rng) -> Form {
    let terms = (0..BASE as u32).filter_map(|k| (rng.u64() % 3 == 0).then(|| (k, rng.k()))).collect();
    Form { c: rng.k(), terms }
}

/// m random products; psi3 is a constant fixed by `t` so that psi1 psi2 = psi3 at t, plus `off`.
fn synthetic(rng: &mut Rng, m: usize, t: &[K], off: K) -> Vec<MulCons> {
    (0..m)
        .map(|_| {
            let (psi1, psi2) = (rand_form(rng), rand_form(rng));
            let psi3 = Form::constant(psi1.eval(t) * psi2.eval(t) + off);
            MulCons { psi1, psi2, psi3 }
        })
        .collect()
}

fn trace_vec(rng: &mut Rng, m: usize) -> Vec<K> {
    (0..BASE + m + 1).map(|_| rng.k()).collect()
}

fn fresh() -> (Transcript, TraceAlloc) {
    let mut a = TraceAlloc::default();
    (0..BASE).for_each(|_| {
        a.take();
    });
    (Transcript::init(&p1(), &kat_public()), a)
}

/// Prover and verifier on `mults`; returns the messages, the forms and the two allocators.
fn lin(mults: &[MulCons], t: &[K]) -> (LinMsgs, [Form; 2], TraceAlloc, TraceAlloc) {
    lin_with(mults, t, lin_prove)
}

fn lin_with(mults: &[MulCons], t: &[K], prove: fn(&mut Transcript, &[MulCons], &[K], &mut TraceAlloc) -> LinMsgs) -> (LinMsgs, [Form; 2], TraceAlloc, TraceAlloc) {
    let ((mut tp, mut ap), (mut tv, mut av)) = (fresh(), fresh());
    let msgs = prove(&mut tp, mults, t, &mut ap);
    let forms = lin_verify(&mut tv, mults, &msgs, &mut av).unwrap();
    assert_eq!(tp.state(), tv.state());
    (msgs, forms, ap, av)
}

#[test]
fn lin_complete() {
    let mut rng = Rng(1);
    for m in [1, 2, 8, 12, 24] {
        let t = trace_vec(&mut rng, m);
        let mults = synthetic(&mut rng, m, &t, K::ZERO);
        let (msgs, forms, ap, av) = lin(&mults, &t);
        assert_eq!(msgs.q.len(), m);
        assert!(forms.iter().all(|f| f.eval(&t) == K::ZERO), "m={m}");
        assert_eq!((ap.used(), av.used()), (BASE + m + 1, BASE + m + 1));
    }
}

#[test]
fn lin_sound() {
    for seed in 0..20 {
        let mut rng = Rng(100 + seed);
        let m = 1 + seed as usize % 6;
        let t = trace_vec(&mut rng, m);
        let mut mults = synthetic(&mut rng, m, &t, K::ZERO);
        let bad = rng.u64() as usize % m;
        mults[bad].psi3 = mults[bad].psi3.add(&Form::constant(K::ONE));
        let (_, forms, ..) = lin_with(&mults, &t, lin_prove_unchecked_TEST_ONLY);
        assert!(forms[1].eval(&t) != K::ZERO, "seed={seed}");
    }
}

#[test]
fn lin_masked() {
    let mut rng = Rng(2);
    let m = 5;
    let (t1, mut t2) = (trace_vec(&mut rng, m), trace_vec(&mut rng, m));
    t2[..BASE].copy_from_slice(&t1[..BASE]);
    let mults = synthetic(&mut rng, m, &t1, K::ZERO);
    let (a, b) = (lin(&mults, &t1).0, lin(&mults, &t2).0);
    assert!(a.q.iter().zip(&b.q).all(|(x, y)| x != y));
    assert!(a.v != b.v);
}

#[test]
fn lin_verify_rejects_wrong_length() {
    let mut rng = Rng(3);
    let t = trace_vec(&mut rng, 3);
    let mults = synthetic(&mut rng, 3, &t, K::ZERO);
    let (mut msgs, ..) = lin(&mults, &t);
    msgs.q.pop();
    assert_eq!(lin_verify(&mut fresh().0, &mults, &msgs, &mut fresh().1).unwrap_err(), Reject::Length);
}

fn holds(c: &Constraint, u: &[I]) -> bool {
    c.lhs(u) == c.rhs
}

#[test]
fn lcs_statement_positions() {
    let run = honest_run(Variant::ZFree, 1, 12, 7);
    let (sh, ps) = (&run.sh, &run.ps);
    let mut rng = Rng(7);
    let packed = pack(sh, &run.w_star);
    let rho_w: Vec<K> = (0..sh.l_w).map(|_| rng.k()).collect();
    // RS with a trace-dependent form chat3 = masked: chat3(t) = a mle(w*, rho_w).
    let a = rng.k();
    let chat3 = Form::masked(a * mle(&run.w_star, &rho_w) + run.t[0], 0);
    let (mut tp, mut ap) = (run.tr_p.clone(), run.alloc_p.clone());
    let msgs = rs_prove(&mut tp, sh, &run.w_star, &packed, &rho_w[4..], &run.t, &mut ap);
    let (mut tv, mut av) = (run.tr_v.clone(), run.alloc_v.clone());
    let rs = rs_verify(&mut tv, sh, &msgs, a, &chat3, &rho_w, &mut av).unwrap();
    let lmsgs = lin_prove(&mut tp, &run.lay.mults, &run.t, &mut ap);
    let forms = lin_verify(&mut tv, &run.lay.mults, &lmsgs, &mut av).unwrap();
    // The merge masks are not allocated here, so the trace is 2 l_w entries short of tau'.
    assert_eq!(av.used() + 2 * sh.l_w as usize, sh.tau_prime);
    let u = build_u(ps, &packed, &run.t);
    assert_eq!(u.len(), ps.omega_lcs);
    for (k, t) in run.t.iter().enumerate() {
        assert!((0..8).all(|a| u[trace_pos(ps, k, a)] == t.coord(a)));
    }
    let cs = lcs_statement(ps, &rs, &forms);
    assert!(cs.iter().all(|c| holds(c, &u)));
    // L1: exactly the trace coefficients psi_k * beta_a, nothing below omega_I.
    assert_eq!(cs[2].coeffs.len(), 8 * forms[0].terms.len());
    for &(k, psi) in &forms[0].terms {
        for a in 0..8 {
            let want = psi * K(1u128 << (16 * a));
            assert!(cs[2].coeffs.contains(&(trace_pos(ps, k as usize, a), want)));
        }
    }
    assert!(cs[2].coeffs.iter().all(|&(p, _)| p >= sh.omega_i));
    assert!(cs.iter().all(|c| c.coeffs.iter().all(|&(_, x)| x != K::ZERO)));
    // A wrong u breaks the statement.
    let mut bad = u.clone();
    bad[0] = bad[0] + I::ONE;
    assert!(!holds(&cs[0], &bad));
}

#[test]
fn lcs_statement_zero_lam() {
    let ps = p1();
    let mut rng = Rng(9);
    let rho_rs: Vec<K> = (0..ps.shape.l_star).map(|_| rng.k()).collect();
    let rs = RsCons { rs: Form::masked(rng.k(), 3), lam: K::ZERO, rho_rs, chat4: Form::masked(rng.k(), 4) };
    let cs = lcs_statement(&ps, &rs, &[Form::masked(rng.k(), 5), Form::masked(rng.k(), 6)]);
    assert!(cs[0].coeffs.iter().all(|&(p, _)| p >= ps.shape.omega_i));
    assert_eq!(cs[0].coeffs.len(), 8);
    assert_eq!(cs[0].rhs, rs.chat4.c);
}
