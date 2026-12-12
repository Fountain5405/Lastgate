//! The non-hiding reading's parameters, checked without proving anything.
use p3_field::extension::BinomialExtensionField;
use sidecar::hash::F;
use sidecar::layout::WIDTH;
use sidecar::multistark::{EF, PARAMS, Params, TARGET_BITS, build, report};

type EF4 = BinomialExtensionField<F, 4>;

#[test]
fn multistark_parameters_reach_100_bits() {
    let (cfg, derived) = build::<EF>(&PARAMS, WIDTH).expect("configuration is accepted");
    let r = report(&cfg).expect("report");
    assert!(r.unassessed_components().is_empty(), "{:?}", r.unassessed_components());
    let bits = r.security_bits().expect("complete report");
    assert!(bits >= TARGET_BITS as f64, "total {bits}");
    assert!(r.require_security(TARGET_BITS).is_ok());
    assert!(derived["grinding_work_log2"].is_null(), "no grinding expected: {derived}");
}

/// Why the field changed: degree 4 with a 110-bit term target.
#[test]
fn multistark_old_parameters_fail() {
    let old = Params { folding: 4, log_inv_rate: 2, term_bits: 110, pow_bits: 0 };
    // F1: the configuration needs more grinding than the budget allows
    let e = build::<EF4>(&old, WIDTH).err().expect("configuration must be refused");
    assert!(format!("{e:?}").contains("PowBitsExceedBudget"), "{e:?}");
    // F2: with grinding allowed the configuration builds, but the opening cannot be assessed
    let (cfg, _) = build::<EF4>(&Params { pow_bits: 30, ..old }, WIDTH).expect("builds with grinding");
    let r = report(&cfg).expect("report");
    assert!(r.security_bits().is_none() && !r.unassessed_components().is_empty());
    println!("unassessed: {:?}", r.unassessed_components());
    assert!(r.require_security(TARGET_BITS).is_err());
}

/// The per-term target 101 is the smallest one whose total reaches 100 bits; 100 falls short.
/// (The README quotes both totals, 100.2 and 99.7, to the first decimal.)
#[test]
fn multistark_term_target_101_is_the_smallest() {
    let total = |term_bits| {
        let (cfg, _) = build::<EF>(&Params { term_bits, ..PARAMS }, WIDTH).expect("configuration is accepted");
        report(&cfg).expect("report").security_bits().expect("complete report")
    };
    let (at_101, at_100) = (total(101), total(100));
    println!("total at 101: {at_101}, at 100: {at_100}");
    assert!(at_101 >= TARGET_BITS as f64 && at_100 < TARGET_BITS as f64, "{at_101} {at_100}");
    assert!((at_101 - 100.2).abs() <= 0.05 && (at_100 - 99.7).abs() <= 0.05, "{at_101} {at_100}");
}
