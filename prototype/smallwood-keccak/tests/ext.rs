mod common;

use common::{Rng, p512};
use rand::rngs::StdRng;
use rand::{Rng as _, SeedableRng};
use smallwood_keccak::field::{Ext, I, K};
use smallwood_keccak::lcs::{Constraint, LcsProver, lcs_verify, trace_pos};
use smallwood_keccak::sumcheck::{Form, NODES, TraceAlloc, nodes, prove_masked, verify_masked};
use smallwood_keccak::transcript::Stream;
use std::collections::BTreeSet;

#[test]
fn constants_k() {
    assert_eq!((K::BYTES, K::ETA, K::KAPPA, K::SIGMA), (16, 8, 7, 7));
    assert_eq!(1usize << <K as Ext>::SIGMA, 8 * K::BYTES);
    for a in 0..8 {
        assert_eq!(<K as Ext>::beta(a), K(1 << (16 * a)));
    }
    let c: Vec<I> = (1..=8).map(|x| I(x * 0x1111)).collect();
    let x = <K as Ext>::from_coords(&c);
    assert!((0..8).all(|a| <K as Ext>::coord(x, a) == c[a]));
    assert_eq!(<K as Ext>::de(&[0u8; 15]), None);
    let mut b = Vec::new();
    Ext::ser(x, &mut b);
    assert_eq!(<K as Ext>::de(&b), Some(x));
}

#[test]
fn random_matches_d3a_draws() {
    let (mut a, mut b) = (StdRng::seed_from_u64(5), StdRng::seed_from_u64(5));
    for _ in 0..3 {
        let mut f = [0u8; 16];
        b.fill_bytes(&mut f);
        assert_eq!(<K as Ext>::random(&mut a), K(u128::from_le_bytes(f)));
    }
}

#[test]
fn generic_sumcheck_at_k() {
    assert_eq!(nodes::<K>(), NODES);
    let mut rng = Rng(9);
    let tables: Vec<Vec<K>> = (0..4).map(|_| (0..16).map(|_| rng.k()).collect()).collect();
    let combine = |v: &[K]| v[0] * (v[1] + v[3] + v[2] * v[3]);
    let t: Vec<K> = (0..12).map(|_| rng.k()).collect();
    let rs: Vec<K> = (0..4).map(|_| rng.k()).collect();
    let out = prove_masked::<K>(tables.clone(), 3, &combine, &t, &mut TraceAlloc::default(), &mut |i, _| Ok(rs[i])).unwrap();
    assert_eq!(out.r, rs);
    let claim = (0..16).fold(Form::<K>::default(), |a, x| {
        let v: Vec<K> = tables.iter().map(|tb| tb[x]).collect();
        a.add(&Form::constant(combine(&v)))
    });
    let (r, fin) = verify_masked::<K>(&claim, 3, 4, &out.msgs, &mut TraceAlloc::default(), &mut |i, _| Ok(rs[i])).unwrap();
    assert_eq!(r, rs);
    assert_eq!(fin.eval(&t), combine(&out.folded));
}

fn bytes(v: &[K]) -> Vec<u8> {
    v.iter().flat_map(|x| x.0.to_le_bytes()).collect()
}

#[test]
fn stream_ext_equals_k() {
    let v = [K(1), K(12), K(13)];
    let (mut a, mut b) = (Stream::from_bytes_TEST_ONLY(bytes(&v)), Stream::from_bytes_TEST_ONLY(bytes(&v)));
    assert_eq!(a.ext::<K>(), b.k());
    assert_eq!(a.exts::<K>(2), b.ks(2));
    assert_eq!(Stream::from_bytes_TEST_ONLY(bytes(&v)).ext_not_node::<K>(12), K(13));
}

#[test]
fn lcs_generic_at_k() {
    let ps = p512();
    let mut rng = Rng(3);
    let u: Vec<I> = (0..ps.omega_lcs).map(|_| rng.i()).collect();
    let mut prover = LcsProver::commit(&ps, &u, &mut StdRng::seed_from_u64(5));
    let rhs = |cs: &[(usize, K)]| cs.iter().fold(K::ZERO, |a, &(p, c)| a + c.mul_i(u[p]));
    let mut cs: Vec<Constraint<K>> = Vec::new();
    let dense: Vec<(usize, K)> = (0..ps.shape.omega_i).map(|p| (p, rng.k())).collect();
    cs.push(Constraint { rhs: rhs(&dense), coeffs: dense });
    let (k, psi) = (ps.shape.tau_prime / 2, rng.k());
    let tr: Vec<(usize, K)> = (0..K::ETA).map(|a| (trace_pos(&ps, k, a), psi * <K as Ext>::beta(a))).collect();
    cs.push(Constraint { rhs: rhs(&tr), coeffs: tr });
    for _ in 0..2 {
        let mut by_pos = std::collections::BTreeMap::new();
        for _ in 0..5 {
            *by_pos.entry(rng.u64() as usize % ps.omega_lcs).or_insert(K::ZERO) += rng.k();
        }
        let sp: Vec<(usize, K)> = by_pos.into_iter().collect();
        cs.push(Constraint { rhs: rhs(&sp), coeffs: sp });
    }
    let root = prover.decs().root();
    let decs_gamma: Vec<I> = (0..ps.eta_decs * ps.n_tot()).map(|_| rng.i()).collect();
    let h_r = prover.decs().h_r(&decs_gamma);
    let gammas: Vec<K> = (0..cs.len()).map(|_| rng.k()).collect();
    let q = prover.q::<K>(&gammas, &cs);
    assert_eq!(q.len(), ps.d_q() + 1);
    let mut e = BTreeSet::new();
    while e.len() < ps.s_prime {
        e.insert(rng.u64() as usize % ps.n_leaves);
    }
    let e: Vec<usize> = e.into_iter().collect();
    let op = prover.open(&e);
    assert!(lcs_verify::<K>(&ps, &root, &decs_gamma, &h_r, &gammas, &cs, &q, &e, &op));
}
