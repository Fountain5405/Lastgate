mod common;
mod d3b;
use common::{hex, no_panic, seeded};
use d3b::tx_cases::forced;
use d3b::{chosen, kat_proof, masked_values, ok_tx};
use smallwood_keccak::error::{ProveError, Reject};
use smallwood_keccak::field::K256;
use smallwood_keccak::prover::AttemptLog;
use smallwood_keccak::params::{ParamError, ParamSet, Variant};
use smallwood_keccak::proof::{Proof, parse_fixed_ext};
use smallwood_keccak::transcript::{Transcript, init_data_tx};
use smallwood_keccak::tx::{TxHooks, prove_tx_with_hooks_TEST_ONLY, verify_tx_with_hooks_TEST_ONLY};
use smallwood_keccak::tx_ref::{kat_tx, random_tx};
use smallwood_keccak::verifier::VerifierHooks;
use smallwood_keccak::{inspect_tx, prove_plain, prove_tx, verify_plain, verify_tx};

fn parsed(proof: &[u8]) -> Proof<K256> {
    parse_fixed_ext::<K256>(&chosen(), proof).unwrap().0
}

fn all_differ(a: &Proof<K256>, b: &Proof<K256>) {
    let (x, y) = (masked_values(a), masked_values(b));
    assert_eq!((x.len(), y.len()), (635, 635));
    assert!(x.iter().zip(&y).all(|(p, q)| p != q), "a masked value repeats");
    assert!(a.rs.s_hat.iter().zip(&b.rs.s_hat).all(|(p, q)| p != q), "an s_hat repeats");
}

#[test]
fn init_c7() {
    let (public, _) = kat_tx();
    let ps = chosen();
    let d = init_data_tx(&ps, &public);
    assert_eq!(d.len(), 243);
    let words: Vec<u32> = d[..56].chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
    assert_eq!(words, [1, 76, 4, 4096, 79, 28, 53, 9, 26412, 15, 635, 463, 4, 15]);
    assert_eq!(hex(&Transcript::init_tx(&ps, &public).state()), "d95711b79e0fdb1e8ce80a23817b6db6e2b49cf4440291b5570a48b568634548");
}

#[test]
fn kat_round_trip() {
    let (public, _) = kat_tx();
    let (ps, proof) = (chosen(), kat_proof());
    ok_tx(&ps, &public, proof);
    let a_mt = inspect_tx(&ps, &public, proof).unwrap().a_mt;
    assert_eq!(proof.len(), 66373 + 32 * a_mt);
    assert!(proof.len() <= 72773);
    assert_eq!(parsed(proof).pc.unwrap().rounds.len(), 15);
}

#[test]
fn random_tx_round_trip_2048() {
    let (public, w) = random_tx(&mut seeded(3), 0);
    let ps = ParamSet::best_tx(4, 2048).unwrap();
    assert_eq!(ps.s, 72);
    ok_tx(&ps, &public, &prove_tx(&ps, &public, &w, &mut seeded(1)).unwrap());
}

#[test]
fn param_and_public_gate_tx() {
    let (public, w) = kat_tx();
    let nc = ParamError::NotCanonical;
    let toy = ParamSet::forced_tx_TEST_ONLY(4, 1024, 32, 2, 22).unwrap();
    let d3a = common::p1();
    let plain = ParamSet::best_plain256(Variant::ZFree, 1, 12, 2048).unwrap();
    let proof = kat_proof();
    for ps in [&toy, &d3a, &plain] {
        assert_eq!(no_panic(|| verify_tx(ps, &public, proof)), Err(Reject::Params(nc)));
        assert_eq!(no_panic(|| prove_tx(ps, &public, &w, &mut seeded(1))), Err(ProveError::Params(nc)));
    }
    let (_, plain_w) = common::c2();
    assert_eq!(no_panic(|| verify_plain(&chosen(), &common::c2().0, proof)), Err(Reject::Params(nc)));
    assert_eq!(no_panic(|| prove_plain(&chosen(), &common::c2().0, &plain_w, &mut seeded(1))), Err(ProveError::Params(nc)));
    // a canonical set the proof was not made under
    for ps in [ParamSet::tx(4, 4096, 78).unwrap(), ParamSet::best_tx(4, 2048).unwrap()] {
        assert!(no_panic(|| verify_tx(&ps, &public, proof)).is_err());
    }
    // step 0: equal markers are refused before anything else
    let mut same = public.clone();
    same.nf[1] = same.nf[0];
    assert_eq!(no_panic(|| verify_tx(&toy, &same, proof)), Err(Reject::EqualMarkers));
    assert_eq!(no_panic(|| verify_tx(&chosen(), &same, proof)), Err(Reject::EqualMarkers));
    assert!(matches!(no_panic(|| prove_tx(&chosen(), &same, &w, &mut seeded(1))), Err(ProveError::Violation(_))));
    // a changed public input
    let mut other = public.clone();
    other.fee ^= 1;
    assert!(no_panic(|| verify_tx(&chosen(), &other, proof)).is_err());
}

#[test]
fn restart_round_trip_tx() {
    let (public, w) = kat_tx();
    let log = AttemptLog::default();
    let hooks = TxHooks { force_restarts: 1, attempt_log: Some(log.clone()), ..Default::default() };
    let (proof, restarts) = prove_tx_with_hooks_TEST_ONLY(&chosen(), &public, &w, &mut seeded(1), &hooks).unwrap();
    assert_eq!(restarts, 1);
    d3b::assert_fresh_attempts(&log, 2);
    ok_tx(&chosen(), &public, &proof);
    all_differ(&parsed(&proof), &parsed(kat_proof()));
}

#[test]
fn zk_structure_tx() {
    let (public, w) = kat_tx();
    let other = prove_tx(&chosen(), &public, &w, &mut seeded(2)).unwrap();
    let (a, b) = (parsed(&other), parsed(kat_proof()));
    all_differ(&a, &b);
    assert_ne!(a.decs_root(), b.decs_root());
}

/// 8.7 item 4 smoke test of the hook: fee_understated with the delta in m_X and m_Y is rejected (the full test is
/// tx_transcript.rs::delta_prover_rejected).
#[test]
fn pc_delta_forced_proof_rejected() {
    let case = d3b::tx_cases::cases().into_iter().find(|c| c.name == "fee_understated").unwrap();
    let hooks = TxHooks { skip_check: true, filling: Some(forced(case.name)), pc_delta: true, ..Default::default() };
    let (proof, _) = prove_tx_with_hooks_TEST_ONLY(&chosen(), &case.public, &case.witness, &mut seeded(1), &hooks).unwrap();
    let r = no_panic(|| verify_tx_with_hooks_TEST_ONLY(&chosen(), &case.public, &proof, &VerifierHooks::default()));
    assert!(r.is_err());
}
