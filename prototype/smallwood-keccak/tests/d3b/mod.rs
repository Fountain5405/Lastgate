#![allow(dead_code)]
//! Helpers for the D3b tests (tests/common is frozen after Task 1).
pub mod tx_cases;
use crate::common::{self, Rng};
use smallwood_keccak::field::{K, K256, eq_table, rank_f2_ext};
use smallwood_keccak::layout::{Public, PublicParts};
use smallwood_keccak::merge::{chi_vectors, tail_accepts};
use smallwood_keccak::params::{ParamSet, Variant};
use smallwood_keccak::params::{Proto, Shape};
use smallwood_keccak::proof::{Proof, parse_fixed_ext, serialize};
use smallwood_keccak::transcript::Transcript;
use smallwood_keccak::tx_layout::{Filling, input_blocks, region_bits, tx_trace, tx_witness_bits};
use smallwood_keccak::tx_ref::{TxPublic, kat_tx};
use smallwood_keccak::{inspect_plain, inspect_tx, prove_tx, verify_plain, verify_tx};
use std::sync::OnceLock;

pub fn ks(rng: &mut Rng, n: usize) -> Vec<K> {
    (0..n).map(|_| rng.k()).collect()
}

/// A random increasing subset of 0..max (about one in `inv_density`), always holding 0 and max - 1.
pub fn subset(rng: &mut Rng, max: usize, inv_density: u64) -> Vec<u16> {
    (0..max).filter(|&x| x == 0 || x == max - 1 || rng.u64() % inv_density == 0).map(|x| x as u16).collect()
}

/// Synthetic public parts: inputs over x < 1600 for every k < n, outputs over x < 256 for k in `with_output`, None elsewhere.
pub fn synthetic_parts(rng: &mut Rng, n: usize, with_output: &[usize]) -> PublicParts {
    PublicParts {
        input: (0..n).map(|_| subset(rng, 1600, 4)).collect(),
        output: (0..n).map(|k| with_output.contains(&k).then(|| subset(rng, 256, 3))).collect(),
    }
}

/// `ParamSet::best_plain256(v, n, phi, n_leaves)`, unwrapped.
pub fn pp(v: Variant, n: usize, phi: usize, n_leaves: usize) -> ParamSet {
    ParamSet::best_plain256(v, n, phi, n_leaves).unwrap()
}

pub fn rk256(rng: &mut Rng) -> K256 {
    K256([rng.u128(), rng.u128()])
}

/// Multilinear extension of the bit vector v at r over K256, by brute-force sum.
pub fn mle256(v: &[bool], r: &[K256]) -> K256 {
    assert_eq!(v.len(), 1 << r.len());
    let t = eq_table(r);
    v.iter().zip(&t).filter(|(b, _)| **b).fold(K256::ZERO, |a, (_, e)| a + *e)
}

/// `len` accepted tail challenges (3.9), by rejection from `rng`.
pub fn accepted_seq256(rng: &mut Rng, len: usize) -> Vec<K256> {
    let mut r = Vec::new();
    while r.len() < len {
        let c = rk256(rng);
        if tail_accepts(&r, c) {
            r.push(c);
        }
    }
    r
}

/// Rank over F of chi_x(r), x < 256 (or fewer vectors if r is short).
pub fn rank256(r: &[K256]) -> usize {
    rank_f2_ext(&chi_vectors(r)[..256.min(1 << r.len())])
}

/// `proof` verifies in the plain mode, has exactly the length of 5.1 (at most the worst case) and its
/// ring-switching tail challenges have rank 256 (8.4).
pub fn ok_plain(ps: &ParamSet, public: &Public, proof: &[u8]) {
    common::no_panic(|| verify_plain(ps, public, proof)).expect("verify_plain");
    let info = common::no_panic(|| inspect_plain(ps, public, proof)).expect("inspect_plain");
    assert_eq!(proof.len(), ps.proof_len(info.a_mt));
    assert!(proof.len() <= ps.worst_len());
    assert_eq!(rank256(&info.rho_tail), 256);
}
/// The logged (masks, t) of `attempts` prover attempts: all 32-byte elements of different attempts differ, so a restart reuses no mask and no t.
pub fn assert_fresh_attempts(log: &smallwood_keccak::prover::AttemptLog, attempts: usize) {
    let log = log.lock().unwrap();
    assert_eq!(log.len(), attempts);
    let (a, b): (Vec<_>, Vec<_>) = log.iter().cloned().unzip();
    for (what, items) in [("masks", a), ("t", b)] {
        assert!(items.iter().all(|x| x.len() % 32 == 0 && x.len() == items[0].len()), "{what}: shape");
        for (i, x) in items.iter().enumerate() {
            for y in &items[i + 1..] {
                assert!(x.chunks(32).zip(y.chunks(32)).all(|(p, q)| p != q), "{what} element reused across attempts");
            }
        }
    }
}

/// eq(tau, row) by the product of (tau_i or 1 + tau_i) over the bits of `row` (coordinate 0 is the low bit); written out here.
pub fn eq_at(tau: &[K256], row: usize) -> K256 {
    tau.iter().enumerate().fold(K256::ONE, |a, (i, &x)| a * if row >> i & 1 == 1 { x } else { K256::ONE + x })
}

/// The chosen set of 5.5: phi = 4, N = 4096 (s = 79).
pub fn chosen() -> ParamSet {
    ParamSet::best_tx(4, 4096).unwrap()
}

/// `prove_tx(chosen, kat_tx, seed 1)`, once per test binary.
pub fn kat_proof() -> &'static [u8] {
    static P: OnceLock<Vec<u8>> = OnceLock::new();
    P.get_or_init(|| {
        let (public, w) = kat_tx();
        prove_tx(&chosen(), &public, &w, &mut common::seeded(1)).expect("prove_tx")
    })
}

/// `proof` verifies in the transaction mode, has exactly the length of 5.1 (at most the worst case), its ring-switching
/// tail challenges have rank 256 and its five merge gammas are pairwise distinct (8.7 item 4).
pub fn ok_tx(ps: &ParamSet, public: &TxPublic, proof: &[u8]) {
    common::no_panic(|| verify_tx(ps, public, proof)).expect("verify_tx");
    let info = common::no_panic(|| inspect_tx(ps, public, proof)).expect("inspect_tx");
    assert_eq!(proof.len(), ps.proof_len(info.a_mt));
    assert!(proof.len() <= ps.worst_len());
    assert_eq!(rank256(&info.rho_tail), 256);
    assert_eq!(info.gammas.len(), 5);
    for i in 0..5 {
        assert!((i + 1..5).all(|j| info.gammas[i] != info.gammas[j]), "gammas {i}");
    }
}

/// (index, count) of this lab shard: env `SHARD_INDEX`, `SHARD_COUNT`, default (0, 1).
pub fn shard() -> (usize, usize) {
    let get = |k: &str, d: usize| std::env::var(k).map_or(d, |v| v.parse().expect(k));
    let (index, count) = (get("SHARD_INDEX", 0), get("SHARD_COUNT", 1));
    assert!(index < count, "SHARD_INDEX {index} >= SHARD_COUNT {count}");
    (index, count)
}

/// The shape of the transaction mode (n = 76) at `phi`.
pub fn shape(phi: usize) -> Shape {
    Shape::of(Proto::Tx, 76, phi)
}

/// w* of a filling at phi = 4: region, permutations, masks zero.
pub fn ws_of(f: &Filling) -> Vec<bool> {
    let sh = shape(4);
    let region = region_bits(f);
    let tr = tx_trace(&input_blocks(&region));
    smallwood_keccak::layout::w_star_ext::<K256>(&sh, &tx_witness_bits(&sh, &region, &tr), &[K256::ZERO; 16])
}

/// A transcript in the fixed state [7; 32], transaction mode.
pub fn tr0() -> Transcript {
    Transcript::from_state_TEST_ONLY(Proto::Tx, [7; 32])
}

/// 32 bytes from 64 hex digits.
pub fn hex32(s: &str) -> [u8; 32] {
    let b: Vec<u8> = (0..64).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect();
    b.try_into().unwrap()
}

/// The masked trace values of 5.1 (items 3, 4, 4b, 5, 8, 9, 10), in transcript order; the product-check messages only when the proof has them.
pub fn masked_values(p: &Proof<K256>) -> Vec<K256> {
    let mut v = vec![p.m_out];
    for l in &p.layers {
        v.extend(l.l1.iter().flatten().chain(l.vals.iter()).chain(l.l2.iter().flatten()));
    }
    if let Some(pc) = &p.pc {
        v.extend(pc.rounds.iter().flatten().chain(pc.vals.iter()));
    }
    v.extend(p.merge.rounds.iter().flatten());
    v.extend(p.rs.rounds.iter().flatten());
    v.extend(p.lin.q.iter().chain([&p.lin.v]));
    v
}

/// Byte offset of the counters (5.1 item 6): the first byte where the serialization depends on them.
pub fn ctr_start256(ps: &ParamSet, proof: &[u8]) -> usize {
    let (mut p, _) = parse_fixed_ext::<K256>(ps, proof).unwrap();
    let n = p.merge.ctrs.len();
    p.merge.ctrs = vec![0; n];
    let a = serialize(&p);
    p.merge.ctrs = vec![1; n];
    a.iter().zip(serialize(&p)).position(|(x, y)| *x != y).unwrap()
}
