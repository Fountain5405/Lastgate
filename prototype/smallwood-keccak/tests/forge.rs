mod common;
use common::{P, kat_public, ok, p1, seeded};
use smallwood_keccak::forge::{Forger, toy_params, toy_statement};
use smallwood_keccak::error::Reject;
use smallwood_keccak::layout::{Public, Witness};
use smallwood_keccak::params::{ParamSet, Variant};
use smallwood_keccak::prover::{finish_TEST_ONLY, prove, prove_until_q_TEST_ONLY};
use smallwood_keccak::verifier::verify_with_forced_parameters_TEST_ONLY as forced;

/// A forger on a fresh commitment to pub*, from `seed`.
fn forger(ps: &ParamSet, bad: &Public, w: &Witness, seed: u64) -> Forger {
    Forger::new(prove_until_q_TEST_ONLY(ps, bad, w, &mut seeded(seed), true))
}

#[test]
fn structure() {
    let ps = toy_params();
    assert_eq!((ps.n_rows, ps.d_q()), (90, 65));
    let (_, bad, w) = toy_statement();
    let mut failures = 0;
    let mut found = None;
    for seed in 0..200 {
        let f = forger(&ps, &bad, &w, seed);
        assert_eq!(f.false_constraints(), vec![1], "seed {seed}");
        let mut any = false;
        for a in 0..16 {
            let at = f.attempt(a);
            if at.success {
                any = true;
                assert_eq!(forced(&ps, &bad, &at.proof), Ok(()), "seed {seed} attempt {a}");
            } else {
                failures += 1;
                assert!(forced(&ps, &bad, &at.proof).is_err(), "seed {seed} attempt {a}");
            }
        }
        if any {
            assert!(forced(&ps, &bad, &f.control()).is_err(), "control, seed {seed}");
            found = Some(seed);
            break;
        }
    }
    println!("first commitment with a success: seed {found:?}");
    assert!(found.is_some(), "no success in 200 commitments");
    assert!(failures >= 3);
}

#[test]
#[ignore = "lab: 100,000 attempts on 6,250 commitments"]
fn tightness_a() {
    let ps = toy_params();
    let (_, bad, w) = toy_statement();
    let mut count = 0;
    for seed in 0..6250 {
        let f = forger(&ps, &bad, &w, seed);
        assert_eq!(f.false_constraints(), vec![1], "seed {seed}");
        for a in 0..16 {
            let at = f.attempt(a);
            let acc = forced(&ps, &bad, &at.proof).is_ok();
            assert_eq!(acc, at.success, "seed {seed} attempt {a}");
            count += acc as usize;
        }
        if (seed + 1) % 500 == 0 {
            println!("tightness_a: {} commitments, successes so far {count}", seed + 1);
        }
    }
    println!("successes {count} (expected 397.1)");
    assert!((318..=476).contains(&count), "{count}");
}

#[test]
#[ignore = "lab: 5,000 trials of up to 16 attempts"]
fn factor_q_b() {
    let ps = toy_params();
    let (_, bad, w) = toy_statement();
    let mut count = 0;
    for seed in 0..5000 {
        let f = forger(&ps, &bad, &w, 1_000_000 + seed);
        assert_eq!(f.false_constraints(), vec![1], "trial {seed}");
        let mut accepted = false;
        for a in 0..16 {
            let at = f.attempt(a);
            let acc = forced(&ps, &bad, &at.proof).is_ok();
            assert_eq!(acc, at.success, "trial {seed} attempt {a}");
            accepted |= acc;
        }
        count += accepted as usize;
        if (seed + 1) % 500 == 0 {
            println!("factor_q_b: {} trials, successes so far {count}", seed + 1);
        }
    }
    println!("trials with a success {count} (expected 308.4)");
    assert!((241..=376).contains(&count), "{count}");
}

#[test]
#[ignore = "lab: 1,000 honest toy, 1,000 honest per variant at Table 1 n = 1 on the KAT statement, 1,000 control proofs"]
fn controls() {
    let ps = toy_params();
    let (public, bad, w) = toy_statement();
    for seed in 0..1000 {
        let c = prove_until_q_TEST_ONLY(&ps, &public, &w, &mut seeded(seed), false);
        assert_eq!(forced(&ps, &public, &finish_TEST_ONLY(&c, &c.q()).0), Ok(()), "honest {seed}");
        assert_eq!(forced(&ps, &bad, &forger(&ps, &bad, &w, seed).control()), Err(Reject::Opening), "control {seed}");
    }
    let (public, w) = (kat_public(), Witness { x: vec![[0; 21]] });
    for ps in [p1(), P(Variant::ZCommitted, 1, 12, 2048)] {
        for seed in 0..1000 {
            ok(&ps, &public, &prove(&ps, &public, &w, &mut seeded(seed)).unwrap());
        }
    }
}
