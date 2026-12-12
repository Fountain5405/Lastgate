mod common;
mod d3b;
use common::{no_panic, seeded};
use d3b::{chosen, ok_tx, shard};
use smallwood_keccak::error::Reject;
use smallwood_keccak::forge::{Forger, toy_tx_params, toy_tx_statement};
use smallwood_keccak::params::ParamSet;
use smallwood_keccak::prover::finish_TEST_ONLY;
use smallwood_keccak::tx::{TxHooks, prove_tx, prove_tx_until_q_TEST_ONLY};
use smallwood_keccak::tx::verify_tx_with_forced_parameters_TEST_ONLY as forced_raw;
use smallwood_keccak::tx_ref::{TxPublic, TxWitness};
use std::time::Instant;

fn forced(ps: &ParamSet, public: &TxPublic, proof: &[u8]) -> Result<(), Reject> {
    no_panic(|| forced_raw(ps, public, proof))
}

/// A commitment on pub* by the true witness (8.1), the forger over it. Passing the KAT public instead
/// gives no false constraint: the constraints are built from the prover's public, so it must be pub*.
fn forger(ps: &ParamSet, bad: &TxPublic, w: &TxWitness, seed: u64) -> Forger<smallwood_keccak::field::K256> {
    let hooks = TxHooks { skip_check: true, ..Default::default() };
    Forger::new(prove_tx_until_q_TEST_ONLY(ps, bad, w, &mut seeded(seed), &hooks))
}

/// Success flag against verifier acceptance on the 16 attempts of one commitment; returns (successes, any success).
fn run_attempts(f: &Forger<smallwood_keccak::field::K256>, ps: &ParamSet, bad: &TxPublic, tag: &str) -> usize {
    let mut count = 0;
    for a in 0..16 {
        let at = f.attempt(a);
        let want = if at.success { Ok(()) } else { Err(Reject::Opening) };
        assert_eq!(forced(ps, bad, &at.proof), want, "{tag} attempt {a}");
        count += at.success as usize;
    }
    count
}

#[test]
fn structure_tx() {
    let ps = toy_tx_params();
    assert_eq!((ps.n_rows, ps.d_q()), (1143, 65));
    let (_, bad, w) = toy_tx_statement();
    let t = Instant::now();
    let f = forger(&ps, &bad, &w, 0);
    println!("commit: {:?}", t.elapsed());
    assert_eq!(f.false_constraints(), vec![1]);
    assert_eq!(forced(&ps, &bad, &f.control()), Err(Reject::Opening));
    let (mut failures, mut successes) = (0, 0);
    let t = Instant::now();
    for a in 0..16 {
        let at = f.attempt(a);
        if at.success {
            successes += 1;
            assert_eq!(forced(&ps, &bad, &at.proof), Ok(()), "attempt {a}");
        } else {
            failures += 1;
            if failures <= 3 {
                assert_eq!(forced(&ps, &bad, &at.proof), Err(Reject::Opening), "attempt {a}");
            }
        }
    }
    println!("16 attempts with verification: {:?}; successes {successes}", t.elapsed());
    assert!(failures >= 3);
}

/// Found by a one-off search: commitment seed 18, attempt 7 is the first success (296th attempt in order).
/// Re-run the search for a new pinned seed if the RNG use or the transcript changes.
#[test]
fn structure_tx_pinned_success() {
    let ps = toy_tx_params();
    let (_, bad, w) = toy_tx_statement();
    let f = forger(&ps, &bad, &w, 18);
    assert_eq!(f.false_constraints(), vec![1]);
    let at = f.attempt(7);
    assert!(at.success);
    assert_eq!(forced(&ps, &bad, &at.proof), Ok(()));
    assert_eq!(forced(&ps, &bad, &f.control()), Err(Reject::Opening));
}

#[test]
#[ignore = "lab: commitments until a success (cap 200), accepted under pub*"]
fn structure_tx_success() {
    let ps = toy_tx_params();
    let (_, bad, w) = toy_tx_statement();
    for seed in 0..200 {
        let f = forger(&ps, &bad, &w, seed);
        assert_eq!(f.false_constraints(), vec![1], "seed {seed}");
        if run_attempts(&f, &ps, &bad, &format!("seed {seed}")) > 0 {
            assert_eq!(forced(&ps, &bad, &f.control()), Err(Reject::Opening), "control, seed {seed}");
            println!("first commitment with a success: seed {seed}");
            return;
        }
    }
    panic!("no success in 200 commitments");
}

#[test]
#[ignore = "lab: 100,000 attempts on 6,250 commitments; sharded"]
fn tightness_a_tx() {
    let ps = toy_tx_params();
    let (_, bad, w) = toy_tx_statement();
    let (index, count) = shard();
    let (mut successes, mut units) = (0, 0);
    for seed in (0..6250u64).filter(|s| *s as usize % count == index) {
        let f = forger(&ps, &bad, &w, seed);
        assert_eq!(f.false_constraints(), vec![1], "seed {seed}");
        successes += run_attempts(&f, &ps, &bad, &format!("seed {seed}"));
        units += 16;
    }
    println!("SHARD tightness_a_tx {index}/{count} {successes} {units}");
    if count == 1 {
        println!("successes {successes} (expected 397.1)");
        assert!((318..=476).contains(&successes), "{successes}");
    }
}

#[test]
#[ignore = "lab: 5,000 trials of up to 16 attempts; sharded"]
fn factor_q_b_tx() {
    let ps = toy_tx_params();
    let (_, bad, w) = toy_tx_statement();
    let (index, count) = shard();
    let (mut successes, mut units) = (0, 0);
    for seed in (0..5000u64).filter(|s| *s as usize % count == index) {
        let f = forger(&ps, &bad, &w, 1_000_000 + seed);
        assert_eq!(f.false_constraints(), vec![1], "trial {seed}");
        successes += (run_attempts(&f, &ps, &bad, &format!("trial {seed}")) > 0) as usize;
        units += 1;
    }
    println!("SHARD factor_q_b_tx {index}/{count} {successes} {units}");
    if count == 1 {
        println!("trials with a success {successes} (expected 308.4)");
        assert!((241..=376).contains(&successes), "{successes}");
    }
}

#[test]
#[ignore = "lab: 1,000 honest toy proofs, 1,000 honest chosen-set proofs, 1,000 controls; sharded"]
fn controls_tx() {
    let ps = toy_tx_params();
    let (public, bad, w) = toy_tx_statement();
    let (index, count) = shard();
    let (mut passed, mut units) = (0, 0);
    for seed in (0..1000u64).filter(|s| *s as usize % count == index) {
        let honest = prove_tx_until_q_TEST_ONLY(&ps, &public, &w, &mut seeded(seed), &TxHooks::default());
        passed += (forced(&ps, &public, &finish_TEST_ONLY(&honest, &honest.q()).0) == Ok(())) as usize;
        let proof = prove_tx(&chosen(), &public, &w, &mut seeded(seed)).expect("prove_tx");
        ok_tx(&chosen(), &public, &proof);
        passed += 1;
        passed += (forced(&ps, &bad, &forger(&ps, &bad, &w, seed).control()) == Err(Reject::Opening)) as usize;
        units += 3;
    }
    println!("SHARD controls_tx {index}/{count} {passed} {units}");
    assert_eq!(passed, units);
}
