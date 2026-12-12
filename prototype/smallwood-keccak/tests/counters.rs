//! Spec 8.5 (b), C.8: the counter check and the MG_CTR absorption, on both sides.
mod common;
use common::{ctr_start, hooked, no_panic, p1, seeded, stmt};
use smallwood_keccak::error::Reject;
use smallwood_keccak::prover::ProverHooks;
use smallwood_keccak::verifier::{VerifierHooks, challenge_digests_TEST_ONLY, verify_with_hooks_TEST_ONLY};
use smallwood_keccak::{inspect, prove, verify};

#[test]
fn second_accepted_rejected() {
    let (ps, (public, w)) = (p1(), stmt(1, 1));
    for i in [1, 3, 7, 8, ps.shape.l_star as usize] {
        let proof = hooked(&ps, &public, &w, &ProverHooks { second_accepted_in: Some(i), ..Default::default() });
        // valid in every respect but minimality: the fixed part parses and replays on the proof's own counters, the length is in range
        assert!(challenge_digests_TEST_ONLY(&ps, &public, &proof).is_some(), "round {i}");
        assert!((ps.fixed_len()..=ps.worst_len()).contains(&proof.len()), "round {i}");
        assert_eq!(no_panic(|| verify(&ps, &public, &proof)), Err(Reject::Counter), "round {i}");
    }
}

#[test]
fn mg_ctr_both_sides() {
    let (ps, (public, w)) = (p1(), stmt(1, 1));
    let skipping = hooked(&ps, &public, &w, &ProverHooks { skip_mg_ctr: true, ..Default::default() });
    // Which check fires first varies (Counter at round 7, else Opening, or Length as E moves); only Err is pinned.
    assert!(no_panic(|| verify(&ps, &public, &skipping)).is_err());
    let honest = prove(&ps, &public, &w, &mut seeded(1)).unwrap();
    let hook = VerifierHooks { skip_mg_ctr: true };
    assert!(no_panic(|| verify_with_hooks_TEST_ONLY(&ps, &public, &honest, &hook)).is_err());
    // control: the two skips agree with each other, so the hook itself is not what rejects
    assert_eq!(no_panic(|| verify_with_hooks_TEST_ONLY(&ps, &public, &skipping, &hook)), Ok(()));
}

/// Round 7 rejects 71% of candidates, so some seed has ctr_7 > 0; ctr_7 - 1 is then a smaller counter whose candidate the
/// predicate rejects (ctr_7 is the smallest accepted), and the verifier's `check_counter` is the first check to fail.
#[test]
fn rejected_candidate_counter() {
    let (ps, (public, w)) = (p1(), stmt(1, 1));
    let proof = (1..=20)
        .map(|seed| prove(&ps, &public, &w, &mut seeded(seed)).unwrap())
        .find(|p| inspect(&ps, &public, p).unwrap().ctrs[6] > 0)
        .expect("a seed with ctr_7 > 0");
    let at = ctr_start(&ps) + 6;
    let mut bad = proof.clone();
    bad[at] -= 1;
    assert_eq!(no_panic(|| verify(&ps, &public, &proof)), Ok(()));
    assert_eq!(no_panic(|| verify(&ps, &public, &bad)), Err(Reject::Counter));
}
