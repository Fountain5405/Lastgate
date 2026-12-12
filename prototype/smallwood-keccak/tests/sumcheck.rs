mod common;

use common::{Rng, kat_public, p1};
use smallwood_keccak::error::Reject;
use smallwood_keccak::field::{K, eq_table, lagrange_at, ser_k};
use smallwood_keccak::sumcheck::*;
use smallwood_keccak::transcript::{Transcript, label};

fn rand_t(rng: &mut Rng, n: usize) -> Vec<K> {
    (0..n).map(|_| rng.k()).collect()
}

fn challenge(tr: &mut Transcript, msgs: &[K]) -> K {
    let mut b = Vec::new();
    msgs.iter().for_each(|&m| ser_k(m, &mut b));
    tr.absorb(label::MG, &b);
    tr.chal(label::MG_R).k()
}

fn combine2(v: &[K]) -> K {
    v[0] * v[1]
}

fn combine3(v: &[K]) -> K {
    v[0] * (v[1] + v[3] + v[2] * v[3])
}

fn dot_eq(table: &[K], r: &[K]) -> K {
    eq_table(r).iter().zip(table).fold(K::ZERO, |a, (&e, &x)| a + e * x)
}

struct Run {
    t: Vec<K>,
    p: ProverOut,
    r: Vec<K>,
    chat: Form,
    used: (usize, usize),
    mles: Vec<K>,
}

fn run(rng: &mut Rng, degree: usize, ell: usize, claim_shift: K) -> Run {
    let combine: &dyn Fn(&[K]) -> K = if degree == 2 { &combine2 } else { &combine3 };
    let ntab = if degree == 2 { 2 } else { 4 };
    let tables: Vec<Vec<K>> = (0..ntab).map(|_| rand_t(rng, 1 << ell)).collect();
    let claim = (0..1 << ell).fold(K::ZERO, |a, b| {
        a + combine(&tables.iter().map(|t| t[b]).collect::<Vec<_>>())
    });
    let t = rand_t(rng, degree * ell);
    let (ps, public) = (p1(), kat_public());
    let mut tr = Transcript::init(&ps, &public);
    let mut pa = TraceAlloc::default();
    let p = prove_masked(tables.clone(), degree, combine, &t, &mut pa, &mut |_, m| Ok(challenge(&mut tr, m))).unwrap();
    let mut tr = Transcript::init(&ps, &public);
    let mut va = TraceAlloc::default();
    let (r, chat) = verify_masked(&Form::constant(claim + claim_shift), degree, ell, &p.msgs, &mut va, &mut |_, m| {
        Ok(challenge(&mut tr, m))
    })
    .unwrap();
    let mles = tables.iter().map(|tb| dot_eq(tb, &r)).collect();
    Run { t, p, r, chat, used: (pa.used(), va.used()), mles }
}

#[test]
fn forms() {
    let mut rng = Rng(1);
    let t = rand_t(&mut rng, 6);
    let f = Form { c: rng.k(), terms: vec![(1, rng.k()), (4, rng.k())] };
    let g = Form { c: rng.k(), terms: vec![(0, rng.k()), (4, rng.k()), (5, rng.k())] };
    assert_eq!(f.add(&g).eval(&t), f.eval(&t) + g.eval(&t));
    let k = rng.k();
    assert_eq!(f.scale(k).eval(&t), k * f.eval(&t));
    assert_eq!(f.scale(K::ZERO), Form::default());
    let m = rng.k();
    assert_eq!(Form::masked(m, 3).eval(&t), m + t[3]);
    assert_eq!(Form::constant(m).eval(&t), m);
    assert_eq!(f.add(&f), Form::default());
    let s = f.add(&g);
    assert!(s.terms.windows(2).all(|w| w[0].0 < w[1].0) && s.terms.iter().all(|x| x.1 != K::ZERO));
}

#[test]
fn nodes() {
    for i in 0..4 {
        for j in 0..i {
            assert_ne!(NODES[i], NODES[j]);
        }
    }
    for d in [2, 3] {
        for j in 0..=d {
            let l = lagrange_at(&NODES[..=d], NODES[j]);
            assert!(l.iter().enumerate().all(|(i, &v)| v == if i == j { K::ONE } else { K::ZERO }));
        }
    }
}

#[test]
fn honest() {
    let mut rng = Rng(2);
    for degree in [2, 3] {
        for ell in [1, 4, 11] {
            let x = run(&mut rng, degree, ell, K::ZERO);
            assert_eq!(x.r, x.p.r);
            assert_eq!(x.used, (degree * ell, degree * ell));
            let folded = combine_of(degree, &x.p.folded);
            assert_eq!(x.chat.eval(&x.t), folded);
            assert_eq!(folded, combine_of(degree, &x.mles));
            assert_eq!(x.p.folded, x.mles);
        }
    }
}

fn combine_of(degree: usize, v: &[K]) -> K {
    if degree == 2 { combine2(v) } else { combine3(v) }
}

#[test]
fn false_claim() {
    for seed in 0..20 {
        let mut rng = Rng(100 + seed);
        let degree = 2 + (seed as usize % 2);
        let x = run(&mut rng, degree, 4, K::ONE);
        assert_ne!(x.chat.eval(&x.t), combine_of(degree, &x.p.folded));
    }
}

#[test]
fn masks_hide() {
    let mut rng = Rng(3);
    let tables: Vec<Vec<K>> = (0..2).map(|_| rand_t(&mut rng, 16)).collect();
    let msgs = |t: &[K]| {
        let mut a = TraceAlloc::default();
        prove_masked(tables.clone(), 2, &combine2, t, &mut a, &mut |_, _| Ok(K::ONE)).unwrap().msgs
    };
    let (m1, m2) = (msgs(&rand_t(&mut rng, 8)), msgs(&rand_t(&mut rng, 8)));
    assert!(m1.iter().flatten().zip(m2.iter().flatten()).all(|(a, b)| a != b));
}

#[test]
fn bad_shape() {
    let mut rng = Rng(4);
    let x = run(&mut rng, 3, 4, K::ZERO);
    let go = |rounds: usize, msgs: &[Vec<K>]| {
        verify_masked(&Form::default(), 3, rounds, msgs, &mut TraceAlloc::default(), &mut |_, _| Ok(K::ONE)).err()
    };
    assert_eq!(go(3, &x.p.msgs), Some(Reject::Length));
    assert_eq!(go(4, &x.p.msgs[..3]), Some(Reject::Length));
    let mut short = x.p.msgs.clone();
    short[2].pop();
    assert_eq!(go(4, &short), Some(Reject::Length));
    assert_eq!(go(4, &[]), Some(Reject::Length));
}
