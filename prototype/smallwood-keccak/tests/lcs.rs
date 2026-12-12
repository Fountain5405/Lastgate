mod common;

use common::{Rng, p1, p512};
use rand::SeedableRng;
use rand::rngs::StdRng;
use smallwood_keccak::field::{I, K};
use smallwood_keccak::lcs::*;
use smallwood_keccak::params::{ParamSet, Variant};
use smallwood_keccak::poly::{eval, om_point};
use std::collections::BTreeSet;

#[test]
fn power_sum_rule() {
    for n_leaves in [512, 2048] {
        for s in 1..=80 {
            let Ok(ps) = ParamSet::new(Variant::ZFree, 1, 12, n_leaves, s) else { continue };
            let pi = |k: usize| (0..s).fold(I::ZERO, |a, j| a + om_point(n_leaves, j).pow(k as u128));
            let (ks, p) = power_sum_index(&ps);
            assert!((0..ks).all(|k| pi(k) == I::ZERO), "N {n_leaves} s {s}");
            assert!(p != I::ZERO && p == pi(ks), "N {n_leaves} s {s}");
            if s % 2 == 1 {
                assert_eq!(ks, 0);
            }
        }
    }
}

#[test]
fn mask_sums_to_zero() {
    let mut rng = Rng(7);
    for ps in [p512(), p1()] {
        let mut srng = StdRng::seed_from_u64(11);
        for _ in 0..20 {
            let pieces = sample_mask_pieces(&ps, &mut srng);
            assert_eq!(pieces.len(), 16);
            assert!(pieces.iter().all(|p| p.len() == ps.s + ps.s_prime));
            let m = |a: usize, z: I| eval(&pieces[2 * a], z) + z.pow(ps.s as u128) * eval(&pieces[2 * a + 1], z);
            for a in 0..8 {
                let sum = (0..ps.s).fold(I::ZERO, |t, j| t + m(a, om_point(ps.n_leaves, j)));
                assert_eq!(sum, I::ZERO);
            }
            let z = rng.i();
            let vals: Vec<I> = pieces.iter().map(|p| eval(p, z)).collect();
            let mz = mask_at(&ps, &vals, z);
            for a in 0..8 {
                assert_eq!(mz.coord(a), m(a, z));
            }
        }
    }
}

struct Fixture {
    ps: ParamSet,
    u: Vec<I>,
    root: [u8; 32],
    decs_gamma: Vec<I>,
    h_r: [u8; 32],
    gammas: Vec<K>,
    cs: Vec<Constraint>,
    q: Vec<K>,
    e: Vec<usize>,
    op: LcsOpening,
}

fn rhs(cs: &[(usize, K)], u: &[I]) -> K {
    cs.iter().fold(K::ZERO, |a, &(p, c)| a + c.mul_i(u[p]))
}

fn fixture(ps: ParamSet) -> Fixture {
    let mut rng = Rng(3);
    let u: Vec<I> = (0..ps.omega_lcs).map(|_| rng.i()).collect();
    let mut prover = LcsProver::commit(&ps, &u, &mut StdRng::seed_from_u64(5));
    let mut cs = Vec::new();
    let dense: Vec<(usize, K)> = (0..ps.shape.omega_i).map(|p| (p, rng.k())).collect();
    cs.push(Constraint { rhs: rhs(&dense, &u), coeffs: dense });
    let (k, psi) = (ps.shape.tau_prime / 2, rng.k());
    let tr: Vec<(usize, K)> = (0..8).map(|a| (trace_pos(&ps, k, a), psi * K(1 << (16 * a)))).collect();
    cs.push(Constraint { rhs: rhs(&tr, &u), coeffs: tr });
    for _ in 0..2 {
        let sp: Vec<(usize, K)> = (0..5).map(|_| (rng.u64() as usize % ps.omega_lcs, rng.k())).collect();
        let mut by_pos = std::collections::BTreeMap::new();
        for (p, c) in sp {
            *by_pos.entry(p).or_insert(K::ZERO) += c;
        }
        let sp: Vec<(usize, K)> = by_pos.into_iter().collect();
        cs.push(Constraint { rhs: rhs(&sp, &u), coeffs: sp });
    }
    let root = prover.decs().root();
    let decs_gamma: Vec<I> = (0..ps.eta_decs * ps.n_tot()).map(|_| rng.i()).collect();
    let h_r = prover.decs().h_r(&decs_gamma);
    let gammas: Vec<K> = (0..cs.len()).map(|_| rng.k()).collect();
    let q = prover.q(&gammas, &cs);
    let mut e = BTreeSet::new();
    while e.len() < ps.s_prime {
        e.insert(rng.u64() as usize % ps.n_leaves);
    }
    let e: Vec<usize> = e.into_iter().collect();
    let op = prover.open(&e);
    Fixture { ps, u, root, decs_gamma, h_r, gammas, cs, q, e, op }
}

fn verify(f: &Fixture, gammas: &[K], cs: &[Constraint], q: &[K], op: &LcsOpening) -> bool {
    lcs_verify(&f.ps, &f.root, &f.decs_gamma, &f.h_r, gammas, cs, q, &f.e, op)
}

#[test]
fn honest_lcs() {
    for ps in [p512(), p1()] {
        let f = fixture(ps);
        assert_eq!(f.q.len(), f.ps.d_q() + 1);
        assert_eq!(f.u.len(), f.ps.omega_lcs);
        assert!(verify(&f, &f.gammas, &f.cs, &f.q, &f.op));
    }
}

#[test]
fn false_constraint() {
    let f = fixture(p512());
    let mut cs = f.cs.clone();
    cs[0].rhs += K::ONE;
    assert!(!verify(&f, &f.gammas, &cs, &f.q, &f.op));
}

#[test]
fn tampering() {
    let f = fixture(p512());
    for i in 0..f.q.len() {
        let mut q = f.q.clone();
        q[i] += K::ONE;
        assert!(!verify(&f, &f.gammas, &f.cs, &q, &f.op), "q[{i}]");
    }
    let mut op = f.op.clone();
    op.rows_at_e[0][0] += I::ONE;
    assert!(!verify(&f, &f.gammas, &f.cs, &f.q, &op));
    let mut g = f.gammas.clone();
    g[1] += K::ONE;
    assert!(!verify(&f, &g, &f.cs, &f.q, &f.op));
    // Lengths: false, no panic.
    let mut q = f.q.clone();
    q.pop();
    assert!(!verify(&f, &f.gammas, &f.cs, &q, &f.op));
    q.extend([K::ZERO, K::ZERO]);
    assert!(!verify(&f, &f.gammas, &f.cs, &q, &f.op));
    assert!(!verify(&f, &f.gammas[1..], &f.cs, &f.q, &f.op));
    let mut op = f.op.clone();
    op.rows_at_e.pop();
    assert!(!verify(&f, &f.gammas, &f.cs, &f.q, &op));
    let mut op = f.op.clone();
    op.rows_at_e[0].pop();
    assert!(!verify(&f, &f.gammas, &f.cs, &f.q, &op));
    let mut cs = f.cs.clone();
    cs[2].coeffs.push((f.ps.omega_lcs, K::ONE));
    assert!(!verify(&f, &f.gammas, &cs, &f.q, &f.op));
    let mut e = f.e.clone();
    e[0] = 1 << 20;
    assert!(!lcs_verify(&f.ps, &f.root, &f.decs_gamma, &f.h_r, &f.gammas, &f.cs, &f.q, &e, &f.op));
}

#[test]
fn constraint_lhs() {
    let mut r = Rng(77);
    for _ in 0..20 {
        let u: Vec<I> = (0..50).map(|_| r.i()).collect();
        let coeffs: Vec<(usize, K)> = (0..8).map(|_| ((r.u64() % 50) as usize, r.k())).collect();
        let c = Constraint { coeffs, rhs: r.k() };
        assert_eq!(c.lhs(&u), c.coeffs.iter().fold(K::ZERO, |a, &(p, x)| a + x.mul_i(u[p])));
    }
}
