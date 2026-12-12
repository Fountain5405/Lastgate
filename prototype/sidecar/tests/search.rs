//! Arithmetic only: these call the estimator and `fit`, never a prover.
use sidecar::prove::{Ext, SUPPORTED_EXTS, Settings};
use sidecar::search::*;

const T100U: Target = Target { bits: 100, rule: Rule::UniqueDecoding };

/// `n` distinct grid points spread over the whole grid. The stride is coprime to the grid size
/// (2160), so the samples cycle through every grinding profile and every final polynomial length.
fn sample_with(n: usize, stride: usize) -> Vec<Settings> {
    let g = grid();
    (0..n).map(|i| g[i * stride % g.len()].clone()).collect()
}

fn sample(n: usize) -> Vec<Settings> { sample_with(n, 97) }

#[test]
fn grid_size() {
    assert_eq!(grid().len(), SUPPORTED_EXTS.len() * 9 * 5 * 4 * 4);
}

#[test]
fn fit_meets_target_and_is_minimal() {
    let mut found = 0;
    for p in sample(10) {
        if let Ok(s) = fit(&p, T100U) {
            found += 1;
            assert!(rated_bits(&s, Rule::UniqueDecoding).unwrap() >= 100.0, "{s:?}");
            if s.num_queries > 1 {
                let fewer = Settings { num_queries: s.num_queries - 1, ..s.clone() };
                assert!(rated_bits(&fewer, Rule::UniqueDecoding).unwrap() < 100.0, "{s:?}");
            }
        }
    }
    assert!(found > 0, "no sampled point reached the target, so the test checked nothing");
}

#[test]
fn fit_respects_hiding_floor() {
    for p in sample(30) {
        for t in TARGETS {
            if let Ok(s) = fit(&p, t) { assert!((1usize << s.log_height) >= s.hiding_floor(), "{s:?}"); }
        }
    }
}

#[test]
fn fit_respects_grinding_limit() {
    for p in sample(30) {
        for t in TARGETS {
            if let Ok(s) = fit(&p, t) { assert!(s.grinding_work_log2() <= 20.0, "{s:?}"); }
        }
    }
}

#[test]
fn unreachable_target_is_none() {
    let t = Target { bits: 1000, rule: Rule::ListDecoding };
    for p in sample(10) { assert_eq!(fit(&p, t), Err(NoFit::TargetNotReachedWithin400Queries), "{p:?}"); }
}

/// `fit`'s binary search relies on the rating not falling as the query count grows.
#[test]
fn rating_is_non_decreasing_in_queries() {
    for p in sample(6) {
        for log_height in 7..=9 {
            for rule in [Rule::ListDecoding, Rule::UniqueDecoding] {
                let mut last = f64::NEG_INFINITY;
                for q in (1..=400).step_by(9) {
                    let b = rated_bits(&Settings { log_height, num_queries: q, ..p.clone() }, rule)
                        .unwrap_or(f64::NEG_INFINITY);
                    assert!(b >= last, "{p:?} height {log_height} {rule:?}: {q} queries rate {b} after {last}");
                    last = b;
                }
            }
        }
    }
}

/// How many grid points reach each target at all (run with `--ignored --nocapture` to see the counts).
#[test]
#[ignore = "slow arithmetic, about two minutes"]
fn reachable_counts() {
    let g = grid();
    for t in TARGETS {
        let n = g.iter().filter(|p| fit(p, t).is_ok()).count();
        println!("target {} bits {:?}: {} of {} grid points reachable", t.bits, t.rule, n, g.len());
    }
}

/// Some sampled points reach each kind of target, and every setting returned really meets it.
#[test]
fn sampled_fits_meet_their_targets() {
    let mut found = 0;
    for t in TARGETS {
        for p in sample_with(12, 151) {
            if let Ok(s) = fit(&p, t) {
                found += 1;
                assert!(rated_bits(&s, t.rule).unwrap() >= t.bits as f64, "{s:?}");
            }
        }
    }
    assert!(found > 0, "no sampled point reached any target");
}

fn d8() -> Settings {
    Settings { ext: Ext::D8, log_height: 7, log_blowup: 3, log_final_poly_len: 0, max_log_arity: 4,
               num_queries: 0, batch_pow_bits: 0, commit_pow_bits: 0, query_pow_bits: 0, ood_pow_bits: 0 }
}

#[test]
fn fit_rejects_site_above_19_bits() {
    assert!(fit(&Settings { query_pow_bits: 19, ..d8() }, T100U).is_ok(), "the control must fit");
    assert_eq!(fit(&Settings { query_pow_bits: 20, ..d8() }, T100U), Err(NoFit::GrindingLimit));
}

#[test]
fn fit_rejects_work_above_2_20() {
    let many_rounds = Settings { max_log_arity: 1, batch_pow_bits: 19, commit_pow_bits: 19, ..d8() };
    assert!(Settings { num_queries: 1, ..many_rounds.clone() }.grinding_work_log2() > 20.0, "premise");
    assert_eq!(fit(&many_rounds, T100U), Err(NoFit::GrindingLimit));
    assert!(fit(&Settings { commit_pow_bits: 0, ..many_rounds }, T100U).is_ok(), "the control must fit");
}

/// The prover is single-threaded, which the output files claim (`threads: 1`, `parallel_feature:
/// false`). Plonky3 is parallel only through `rayon`, so neither the lock file nor the manifest may
/// mention it or a `parallel` feature.
#[test]
fn build_is_single_threaded() {
    assert!(!include_str!("../Cargo.lock").contains("name = \"rayon\""));
    assert!(!include_str!("../Cargo.toml").contains("parallel"));
}

/// Each way a grid point can fail to fit is reported as its own reason (found by scanning the grid).
#[test]
fn fit_reports_why_a_point_does_not_fit() {
    let d4 = |log_blowup| Settings { ext: Ext::D4, log_blowup, ..d8() };
    assert_eq!(fit(&d4(2), Target { bits: 100, rule: Rule::ListDecoding }),
               Err(NoFit::TargetNotReachedWithin400Queries));
    assert_eq!(fit(&d4(6), T100U), Err(NoFit::HidingFloorNotMetAtAnyHeight));
    assert_eq!(fit(&Settings { query_pow_bits: 20, ..d8() }, T100U), Err(NoFit::GrindingLimit));
    assert_eq!(NoFit::GrindingLimit.key(), "grinding_limit");
}
