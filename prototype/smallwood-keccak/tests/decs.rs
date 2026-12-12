mod common;

use common::{Rng, hex, kat, p1, p512};
use rand::SeedableRng;
use rand::rngs::StdRng;
use smallwood_keccak::decs::*;
use smallwood_keccak::field::I;
use smallwood_keccak::merkle::Digest;
use smallwood_keccak::params::{ParamSet, Variant};
use std::collections::BTreeSet;

struct Fixture {
    ps: ParamSet,
    prover: DecsProver,
    root: Digest,
    gamma: Vec<I>,
    h_r: Digest,
}

/// Honest rows of degree d_p, except row 0 of degree d_p + 1 when `bad`.
fn fixture(ps: ParamSet, bad: bool, seed: u64) -> Fixture {
    let mut rng = Rng(seed);
    let mut rows: Vec<Vec<I>> = (0..ps.n_tot()).map(|_| (0..=ps.d_p()).map(|_| rng.i()).collect()).collect();
    if bad {
        rows[0].push(I(1));
    }
    let mut prover = DecsProver::commit(&ps, &rows, &mut StdRng::seed_from_u64(seed));
    let root = prover.root();
    let gamma: Vec<I> = (0..ps.eta_decs * ps.n_tot()).map(|_| rng.i()).collect();
    let h_r = prover.h_r(&gamma);
    Fixture { ps, prover, root, gamma, h_r }
}

fn random_e(rng: &mut Rng, ps: &ParamSet) -> Vec<usize> {
    let mut s = BTreeSet::new();
    while s.len() < ps.s_prime {
        s.insert(rng.u64() as usize % ps.n_leaves);
    }
    s.into_iter().collect()
}

impl Fixture {
    fn opened(&self, e: &[usize]) -> (Vec<Vec<I>>, DecsOpening) {
        (e.iter().map(|&j| self.prover.row_values(j)).collect(), self.prover.open(e))
    }
    fn verify(&self, e: &[usize], rv: &[Vec<I>], op: &DecsOpening) -> bool {
        decs_verify(&self.ps, &self.root, &self.gamma, &self.h_r, e, rv, op)
    }
}

fn flip(x: &mut I) {
    x.0 ^= 1;
}

fn honest(ps: ParamSet) {
    let f = fixture(ps, false, 21);
    let mut rng = Rng(22);
    for _ in 0..5 {
        let e = random_e(&mut rng, &f.ps);
        let (rv, op) = f.opened(&e);
        assert_eq!(op.md_at_e.len(), f.ps.s_prime);
        assert_eq!(op.r_at_s.len(), f.ps.s);
        assert!(f.verify(&e, &rv, &op));
    }
}

fn bad_row_rejected(ps: ParamSet) {
    let f = fixture(ps, true, 23);
    let mut rng = Rng(24);
    for _ in 0..50 {
        let e = random_e(&mut rng, &f.ps);
        let (rv, op) = f.opened(&e);
        assert!(!f.verify(&e, &rv, &op));
    }
}

fn tamper(ps: ParamSet) {
    let f = fixture(ps, false, 25);
    let mut rng = Rng(26);
    let e = random_e(&mut rng, &f.ps);
    let (rv, op) = f.opened(&e);
    assert!(f.verify(&e, &rv, &op));
    let mut r = rv.clone();
    flip(&mut r[1][2]);
    assert!(!f.verify(&e, &r, &op));
    let mut o = op.clone();
    flip(&mut o.md_at_e[0][0]);
    assert!(!f.verify(&e, &rv, &o));
    let mut o = op.clone();
    flip(&mut o.r_at_s[0][0]);
    assert!(!f.verify(&e, &rv, &o));
    let mut o = op.clone();
    o.tapes[0][0] ^= 1;
    assert!(!f.verify(&e, &rv, &o));
    let mut o = op.clone();
    o.siblings[0][0] ^= 1;
    assert!(!f.verify(&e, &rv, &o));
    let mut h_r = f.h_r;
    h_r[0] ^= 1;
    assert!(!decs_verify(&f.ps, &f.root, &f.gamma, &h_r, &e, &rv, &op));
    let mut root = f.root;
    root[0] ^= 1;
    assert!(!decs_verify(&f.ps, &root, &f.gamma, &f.h_r, &e, &rv, &op));
    let mut gamma = f.gamma.clone();
    flip(&mut gamma[0]);
    assert!(!decs_verify(&f.ps, &f.root, &gamma, &f.h_r, &e, &rv, &op));
}

fn malformed(ps: ParamSet) {
    let f = fixture(ps, false, 27);
    let mut rng = Rng(28);
    let e = random_e(&mut rng, &f.ps);
    let (rv, op) = f.opened(&e);
    let n = f.ps.n_leaves;
    let mut repeat = e.clone();
    repeat[1] = repeat[0];
    let mut out_of_range = e.clone();
    *out_of_range.last_mut().unwrap() = n;
    let mut unsorted = e.clone();
    unsorted.swap(0, 1);
    for bad_e in [repeat, out_of_range, unsorted, e[1..].to_vec(), [e.clone(), vec![n - 1]].concat(), vec![]] {
        assert!(!f.verify(&bad_e, &rv, &op));
    }
    assert!(!f.verify(&e, &rv[1..], &op));
    assert!(!f.verify(&e, &[rv.clone(), vec![vec![]]].concat(), &op));
    let mut r = rv.clone();
    r[0].pop();
    assert!(!f.verify(&e, &r, &op));
    let mut o = op.clone();
    o.md_at_e.pop();
    assert!(!f.verify(&e, &rv, &o));
    let mut o = op.clone();
    o.md_at_e[0].pop();
    assert!(!f.verify(&e, &rv, &o));
    let mut o = op.clone();
    o.r_at_s.pop();
    assert!(!f.verify(&e, &rv, &o));
    let mut o = op.clone();
    o.r_at_s[0].push(I(0));
    assert!(!f.verify(&e, &rv, &o));
    let mut o = op.clone();
    o.tapes.pop();
    assert!(!f.verify(&e, &rv, &o));
    let mut o = op.clone();
    o.siblings.pop();
    assert!(!f.verify(&e, &rv, &o));
    let mut o = op.clone();
    o.siblings.push([0; 32]);
    assert!(!f.verify(&e, &rv, &o));
    assert!(!decs_verify(&f.ps, &f.root, &f.gamma[1..], &f.h_r, &e, &rv, &op));
    assert!(!decs_verify(&f.ps, &f.root, &[], &f.h_r, &e, &rv, &op));
}

#[test]
fn honest_p512() {
    honest(p512());
}
#[test]
fn honest_p1() {
    honest(p1());
}
#[test]
fn bad_row_rejected_p512() {
    bad_row_rejected(p512());
}
#[test]
fn bad_row_rejected_p1() {
    bad_row_rejected(p1());
}
#[test]
fn tamper_p512() {
    tamper(p512());
}
#[test]
fn tamper_p1() {
    tamper(p1());
}
#[test]
fn malformed_p512() {
    malformed(p512());
}
#[test]
fn malformed_p1() {
    malformed(p1());
}

#[test]
fn unopened_set_is_smallest_outside_e() {
    for ps in [p512(), p1()] {
        let mut rng = Rng(29);
        for _ in 0..20 {
            let e = random_e(&mut rng, &ps);
            let want: Vec<usize> = (0..ps.n_leaves).filter(|j| !e.contains(j)).take(ps.s).collect();
            assert_eq!(unopened_set(&ps, &e), want);
        }
        assert_eq!(unopened_set(&ps, &[0, 1, 2]), (3..3 + ps.s).collect::<Vec<_>>());
    }
}

#[test]
fn kat_leaf_and_hr() {
    let v = Variant::ZFree;
    let tape: [u8; 16] = std::array::from_fn(|i| i as u8);
    let leaf = leaf_digest(v, 5, &[I(1), I(0x1234), I(0xabcd)], &[I(0xff), I(0x8001)], &tape);
    assert_eq!(hex(&leaf), kat("decs.leaf"));
    let rs = vec![vec![I(1), I(2), I(3)], vec![I(0x1000), I(0xffff), I(0)]];
    assert_eq!(hex(&r_poly_hash(v, &rs)), kat("decs.hr"));
}
