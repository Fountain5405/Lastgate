mod common;
mod d3b;
use common::{no_panic, seeded};
use d3b::tx_cases::{RefCase, cases, edge_cases, forced};
use d3b::{chosen, kat_proof, ok_tx};
use smallwood_keccak::error::{ProveError, Reject};
use smallwood_keccak::tx::{TxHooks, prove_tx_with_hooks_TEST_ONLY};
use smallwood_keccak::tx_ref::{Violation, kat_tx};
use smallwood_keccak::{prove_tx, verify_tx};

fn failing_edges() -> Vec<RefCase> {
    edge_cases().into_iter().filter(|c| c.expected.is_err()).collect()
}

/// The forced proof of `c` (the prover's own check skipped) is rejected by the verifier, without a panic.
fn forced_rejected(c: &RefCase) -> Result<(), Reject> {
    let hooks = TxHooks { skip_check: true, filling: Some(forced(c.name)), ..Default::default() };
    let (proof, _) = prove_tx_with_hooks_TEST_ONLY(&chosen(), &c.public, &c.witness, &mut seeded(1), &hooks).expect("forced proof");
    no_panic(|| verify_tx(&chosen(), &c.public, &proof))
}

#[test]
fn refuses_false_cases() {
    let all: Vec<RefCase> = cases().into_iter().chain(failing_edges()).collect();
    let mut n = 0;
    for c in all.iter().filter(|c| c.expected.is_err()) {
        let r = prove_tx(&chosen(), &c.public, &c.witness, &mut seeded(1));
        assert_eq!(r, Err(ProveError::Violation(c.expected.unwrap_err())), "{}", c.name);
        n += 1;
    }
    assert_eq!(n, 32);
    assert_eq!(failing_edges().len(), 4);
}

#[test]
fn equal_markers() {
    let (mut public, _) = kat_tx();
    public.nf[1] = public.nf[0];
    assert_eq!(no_panic(|| verify_tx(&chosen(), &public, kat_proof())), Err(Reject::EqualMarkers));
    assert_eq!(no_panic(|| verify_tx(&chosen(), &public, &[])), Err(Reject::EqualMarkers));
    let c = cases().into_iter().find(|c| c.name == "equal_markers").unwrap();
    assert_eq!(c.expected, Err(Violation::EqualMarkers));
}

#[test]
fn forced_proofs_rejected() {
    for name in ["wrong_sk", "unchained_ok", "fee_understated"] {
        let c = cases().into_iter().find(|c| c.name == name).unwrap();
        assert_eq!(forced_rejected(&c), Err(Reject::Opening), "{name}");
    }
}

/// Review Focus 3: fee = 2^64 - 1 sets all 64 fee bits.
#[test]
fn max_with_fee_round_trip() {
    let c = edge_cases().into_iter().find(|c| c.name == "max_with_fee").unwrap();
    let proof = prove_tx(&chosen(), &c.public, &c.witness, &mut seeded(1)).expect("prove_tx");
    ok_tx(&chosen(), &c.public, &proof);
}

#[test]
#[ignore = "lab: forced proofs of the 27 cases other than equal_markers and the 4 failing edge cases"]
fn all_forced_proofs_rejected() {
    let all: Vec<RefCase> = cases().into_iter().filter(|c| c.name != "equal_markers").chain(failing_edges()).collect();
    let mut accepted = Vec::new();
    for c in &all {
        let r = forced_rejected(c);
        println!("{}: {:?}", c.name, r);
        if r.is_ok() {
            accepted.push(c.name);
        }
    }
    assert!(accepted.is_empty(), "accepted: {accepted:?}");
}

#[test]
#[ignore = "lab: honest proofs of all_zero, max_inputs_overflow, carry_to_bit64_both"]
fn edge_amount_proofs() {
    for name in ["all_zero", "max_inputs_overflow", "carry_to_bit64_both"] {
        let c = edge_cases().into_iter().find(|c| c.name == name).unwrap();
        let proof = prove_tx(&chosen(), &c.public, &c.witness, &mut seeded(1)).expect("prove_tx");
        ok_tx(&chosen(), &c.public, &proof);
        println!("{name}: ok");
    }
}
