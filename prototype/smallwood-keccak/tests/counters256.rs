//! Spec 8.5, C.8 at GF(2^256): the counter check and the MG_CTR absorption, on both sides.
mod common;
mod d3b;
use common::{no_panic, seeded, stmt};
use d3b::{chosen, ctr_start256, pp};
use smallwood_keccak::error::Reject;
use smallwood_keccak::field::K256;
use smallwood_keccak::params::{ParamSet, Variant};
use smallwood_keccak::proof::parse_fixed_ext;
use smallwood_keccak::prover::{ProverHooks, prove_plain_with_hooks_TEST_ONLY};
use smallwood_keccak::tx::{TxHooks, prove_tx_with_hooks_TEST_ONLY};
use smallwood_keccak::tx_ref::kat_tx;
use smallwood_keccak::verifier::{VerifierHooks, verify_plain_with_hooks_TEST_ONLY};
use smallwood_keccak::{inspect_plain, prove_plain, verify_plain, verify_tx};

fn ps256() -> ParamSet {
    pp(Variant::ZFree, 1, 12, 2048)
}

fn hooked(ps: &ParamSet, seed: u64, hooks: &ProverHooks) -> Vec<u8> {
    let (public, w) = stmt(1, 1);
    prove_plain_with_hooks_TEST_ONLY(ps, &public, &w, &mut seeded(seed), hooks).unwrap().0
}

#[test]
fn second_accepted_rejected_256() {
    let (ps, (public, _)) = (ps256(), stmt(1, 1));
    for i in [1, 3, 8, 9, 11] {
        let proof = hooked(&ps, 1, &ProverHooks { second_accepted_in: Some(i), ..Default::default() });
        assert!(parse_fixed_ext::<K256>(&ps, &proof).is_ok(), "round {i}");
        assert!((ps.fixed_len_checked().unwrap()..=ps.worst_len()).contains(&proof.len()), "round {i}");
        assert_eq!(no_panic(|| verify_plain(&ps, &public, &proof)), Err(Reject::Counter), "round {i}");
    }
}

#[test]
fn mg_ctr_both_sides_256() {
    let (ps, (public, w)) = (ps256(), stmt(1, 1));
    let skipping = hooked(&ps, 1, &ProverHooks { skip_mg_ctr: true, ..Default::default() });
    assert!(no_panic(|| verify_plain(&ps, &public, &skipping)).is_err());
    let honest = prove_plain(&ps, &public, &w, &mut seeded(1)).unwrap();
    let hook = VerifierHooks { skip_mg_ctr: true };
    assert!(no_panic(|| verify_plain_with_hooks_TEST_ONLY(&ps, &public, &honest, &hook)).is_err());
    // control: the two skips agree with each other, so the hook itself is not what rejects
    assert_eq!(no_panic(|| verify_plain_with_hooks_TEST_ONLY(&ps, &public, &skipping, &hook)), Ok(()));
}

#[test]
fn counter_bytes_256() {
    let (ps, (public, w)) = (ps256(), stmt(1, 1));
    let proof = prove_plain(&ps, &public, &w, &mut seeded(1)).unwrap();
    let at = ctr_start256(&ps, &proof);
    let ctrs = inspect_plain(&ps, &public, &proof).unwrap().ctrs;
    assert_eq!(ctrs.len(), ps.shape.l_star as usize);
    assert_eq!(&proof[at..at + ctrs.len()], &ctrs[..]);
    for k in 0..ps.shape.l_star as usize {
        for v in (0..=255u8).filter(|&v| v != proof[at + k]) {
            let mut bad = proof.clone();
            bad[at + k] = v;
            assert!(no_panic(|| verify_plain(&ps, &public, &bad)).is_err(), "counter {k} = {v}");
        }
    }
}

/// No round below 8 rejects, so ctr_8 > 0 for most seeds; ctr_8 - 1 is then a smaller counter whose candidate the
/// predicate rejects, and the verifier's counter check is the first to fail.
#[test]
fn rejected_candidate_counter_256() {
    let (ps, (public, w)) = (ps256(), stmt(1, 1));
    let proof = (1..=20)
        .map(|seed| prove_plain(&ps, &public, &w, &mut seeded(seed)).unwrap())
        .find(|p| inspect_plain(&ps, &public, p).unwrap().ctrs[7] > 0)
        .expect("a seed with ctr_8 > 0");
    let info = inspect_plain(&ps, &public, &proof).unwrap();
    assert!(info.ctrs[..7].iter().all(|&c| c == 0));
    let mut bad = proof.clone();
    bad[ctr_start256(&ps, &proof) + 7] -= 1;
    assert_eq!(no_panic(|| verify_plain(&ps, &public, &proof)), Ok(()));
    assert_eq!(no_panic(|| verify_plain(&ps, &public, &bad)), Err(Reject::Counter));
}

#[test]
fn second_accepted_tx() {
    let (public, w) = kat_tx();
    let hooks = TxHooks { second_accepted_in: Some(8), ..Default::default() };
    let (proof, _) = prove_tx_with_hooks_TEST_ONLY(&chosen(), &public, &w, &mut seeded(1), &hooks).unwrap();
    assert_eq!(no_panic(|| verify_tx(&chosen(), &public, &proof)), Err(Reject::Counter));
}
