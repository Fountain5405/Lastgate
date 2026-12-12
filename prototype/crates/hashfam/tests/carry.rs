//! The balance carry's range check, the only guard against a Goldilocks wrap (see `statement.rs`).
//!
//! Limb equations (all mod p, p = 0xFFFFFFFF00000001 = 2^64 - 2^32 + 1), with c the carry:
//!   lo:  in_lo - (out_lo + fee_lo) = c * 2^32
//!   hi:  in_hi + c = out_hi + fee_hi
//! Since 2^64 = 2^32 - 1 (mod p), 2^32 * (2^32 - 1) = -1 (mod p).
//! Downward wrap: inputs exceed outputs + fee by exactly p. Take inputs (p, 0), outputs 0, fee 0.
//!   p = 1 + (2^32 - 1) * 2^32, so in_lo = 1, in_hi = 2^32 - 1. The lo equation says c * 2^32 = 1,
//!   so c = -(2^32 - 1) (as 2^32 * -(2^32 - 1) = 1). The hi equation: (2^32 - 1) + c = 0. Holds.
//! Upward wrap: outputs + fee exceed inputs by exactly p. Take inputs 0, outputs (p, 0), fee 0.
//!   Now the lo equation says -1 = c * 2^32, so c = 2^32 - 1, and hi: 0 + c = 2^32 - 1. Holds.
//! The honest floor carry is always in [-2, 1] when the lo equation holds over the integers; the
//! circuit accepts carry + 2 in [0, 8) only, so both wrapping carries are outside the range.
#![cfg(feature = "test-hooks")]
use hashfam::{HashFamily, PoseidonTree};
use record::{Family, testkit::{honest, scenario}};

const P: u64 = 0xFFFF_FFFF_0000_0001;
const WRAP: i64 = 0xFFFF_FFFF;
const DEPTH: usize = 4;

#[test]
#[ignore = "heavy: run in the lab"]
fn honest_carry_through_the_override_proves() {
    let fam = HashFamily::build(DEPTH);
    let sc = honest::<PoseidonTree>(DEPTH, 1);
    let (st, root) = (sc.statement(), sc.root());
    // 70 + 30 = 60 + 39 + 1: the low limbs balance exactly, carry 0
    let proof = fam.prove_explain_with_carry(&st, &root, &sc.w, &sc.paths(), 0).expect("honest carry proves");
    assert!(fam.verify(&st, &root, &proof));
}

#[test]
#[ignore = "heavy: run in the lab"]
fn carry_range_check_stops_a_wrap_upwards() {
    let fam = HashFamily::build(DEPTH);
    let sc = scenario::<PoseidonTree>(DEPTH, 1, [0, 0], [P, 0], 0);
    let r = fam.prove_explain_with_carry(&sc.statement(), &sc.root(), &sc.w, &sc.paths(), WRAP);
    println!("upward wrap, range check on: {:?}", r.as_ref().map(|p| p.len()));
    assert!(r.is_err());
}

#[test]
#[ignore = "heavy: run in the lab"]
fn carry_range_check_stops_a_wrap_downwards() {
    let fam = HashFamily::build(DEPTH);
    let sc = scenario::<PoseidonTree>(DEPTH, 1, [P, 0], [0, 0], 0);
    let r = fam.prove_explain_with_carry(&sc.statement(), &sc.root(), &sc.w, &sc.paths(), -WRAP);
    println!("downward wrap, range check on: {:?}", r.as_ref().map(|p| p.len()));
    assert!(r.is_err());
}

#[test]
#[ignore = "heavy: run in the lab"]
fn without_the_range_check_the_wrap_is_accepted() {
    let fam = HashFamily::build_unsound_without_carry_range_check(DEPTH);
    let sc = scenario::<PoseidonTree>(DEPTH, 1, [0, 0], [P, 0], 0);
    let (st, root) = (sc.statement(), sc.root());
    let proof = fam
        .prove_explain_with_carry(&st, &root, &sc.w, &sc.paths(), WRAP)
        .expect("the unsound circuit accepts the upward wrap");
    assert!(fam.verify(&st, &root, &proof));
}
