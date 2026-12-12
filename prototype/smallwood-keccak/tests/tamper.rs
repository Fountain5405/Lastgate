mod common;
use common::{Rng, ctr_start, no_panic, p1, seeded, stmt};
use smallwood_keccak::error::Reject;
use smallwood_keccak::layout::Public;
use smallwood_keccak::params::{ParamSet, Variant};
use smallwood_keccak::{inspect, prove, verify};

fn setup(ps: &ParamSet) -> (Public, Vec<u8>) {
    let (public, w) = stmt(1, 1);
    let proof = prove(ps, &public, &w, &mut seeded(1)).unwrap();
    (public, proof)
}

fn check(ps: &ParamSet, public: &Public, proof: &[u8]) -> Result<(), Reject> {
    no_panic(|| verify(ps, public, proof))
}

/// XOR each of 0x01, 0x80 into every `step`-th byte in turn; every result is rejected.
fn flip_all(ps: &ParamSet, public: &Public, proof: &[u8], step: usize) -> usize {
    let mut count = 0;
    for at in (0..proof.len()).step_by(step) {
        for x in [0x01u8, 0x80] {
            let mut bad = proof.to_vec();
            bad[at] ^= x;
            assert!(check(ps, public, &bad).is_err(), "byte {at} ^ {x:#x} accepted");
            count += 1;
        }
    }
    count
}

#[test]
fn truncated_and_extended() {
    let ps = p1();
    let (public, proof) = setup(&ps);
    assert_eq!(check(&ps, &public, &proof), Ok(()));
    let n = proof.len();
    assert_eq!(check(&ps, &public, &[]), Err(Reject::Length));
    for len in (0..200).map(|i| i * n / 200).chain([ps.fixed_len() - 1, ps.fixed_len(), n - 1]) {
        assert_eq!(check(&ps, &public, &proof[..len]), Err(Reject::Length), "prefix {len}");
    }
    for extra in [1, 32] {
        let longer = [proof.clone(), vec![0; extra]].concat();
        assert_eq!(check(&ps, &public, &longer), Err(Reject::Length), "+{extra}");
    }
}

/// Non-lab no-panic sample of 5.1's exact-length rule and of single-bit flips.
#[test]
fn random_truncations_and_flips() {
    let ps = p1();
    let (public, proof) = setup(&ps);
    let mut rng = Rng(2);
    for _ in 0..200 {
        let len = rng.u64() as usize % proof.len();
        assert!(check(&ps, &public, &proof[..len]).is_err(), "prefix {len}");
    }
    for _ in 0..200 {
        let (at, bit) = (rng.u64() as usize % proof.len(), rng.u64() % 8);
        let mut bad = proof.clone();
        bad[at] ^= 1 << bit;
        assert!(check(&ps, &public, &bad).is_err(), "byte {at} bit {bit}");
    }
}

#[test]
fn every_97th_byte() {
    let ps = p1();
    let (public, proof) = setup(&ps);
    eprintln!("{} alterations rejected", flip_all(&ps, &public, &proof, 97));
}

/// Every counter byte (5.1 item 6) set to each of its 255 other values.
#[test]
fn counter_bytes() {
    let ps = p1();
    let (public, proof) = setup(&ps);
    let start = ctr_start(&ps);
    let ctrs = inspect(&ps, &public, &proof).unwrap().ctrs;
    assert_eq!(&proof[start..start + ctrs.len()], &ctrs[..]);
    for at in start..start + ctrs.len() {
        for v in (0..=255u8).filter(|&v| v != proof[at]) {
            let mut bad = proof.clone();
            bad[at] = v;
            assert!(check(&ps, &public, &bad).is_err(), "counter byte {at} = {v}");
        }
    }
}

#[test]
#[ignore = "lab: every byte of one proof per variant, two flips each"]
fn every_byte() {
    for v in [Variant::ZFree, Variant::ZCommitted] {
        let ps = ParamSet::best(v, 1, 12, 2048).unwrap();
        let (public, proof) = setup(&ps);
        eprintln!("{v:?}: {} alterations rejected, 0 accepted", flip_all(&ps, &public, &proof, 1));
    }
}

#[test]
fn parse_fixed_overflow() {
    use smallwood_keccak::params::TABLE1;
    use smallwood_keccak::proof::parse_fixed;
    let proof = [0u8; 64];
    for x in [ParamSet { n_rows: usize::MAX / 4, ..p1() }, ParamSet { s: usize::MAX / 2, ..p1() }] {
        assert_eq!(x.fixed_len_checked(), None);
        assert!(matches!(no_panic(|| parse_fixed(&x, &proof)), Err(Reject::Length)));
    }
    for v in [Variant::ZFree, Variant::ZCommitted] {
        for (n, phi, _) in TABLE1 {
            let ps = ParamSet::best(v, n, phi, 2048).unwrap();
            assert_eq!(ps.fixed_len_checked(), Some(ps.fixed_len()), "{v:?} n {n}");
        }
    }
}
