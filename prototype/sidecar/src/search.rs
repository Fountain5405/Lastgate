//! Which proof settings to try, and the smallest query count that reaches a security target.
//! Arithmetic only: nothing here builds a proof.
use crate::prove::{SUPPORTED_EXTS, Settings, security};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Rule { ListDecoding, UniqueDecoding }

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Target { pub bits: u32, pub rule: Rule }

pub const TARGETS: [Target; 3] = [
    Target { bits: 100, rule: Rule::ListDecoding },
    Target { bits: 128, rule: Rule::ListDecoding },
    Target { bits: 100, rule: Rule::UniqueDecoding },
];

/// `[batch, commit, query, ood]` grinding bits.
pub const POW_PROFILES: [[usize; 4]; 4] = [[0, 0, 0, 0], [0, 0, 16, 0], [0, 0, 19, 0], [14, 14, 18, 14]];

/// log2 of the two element budgets for the largest committed matrix.
pub const MATRIX_BUDGET_LOG2: [u32; 2] = [26, 28];

/// Every combination to try, with `num_queries = 0` and `log_height = 7` as placeholders for `fit`.
pub fn grid() -> Vec<Settings> {
    let mut g = Vec::new();
    for &ext in SUPPORTED_EXTS {
        for log_blowup in 2..=10 {
            for max_log_arity in 1..=5 {
                for log_final_poly_len in [0, 2, 4, 6] {
                    for [batch_pow_bits, commit_pow_bits, query_pow_bits, ood_pow_bits] in POW_PROFILES {
                        g.push(Settings { ext, log_height: 7, log_blowup, log_final_poly_len, max_log_arity,
                                          num_queries: 0, batch_pow_bits, commit_pow_bits, query_pow_bits,
                                          ood_pow_bits });
                    }
                }
            }
        }
    }
    g
}

/// The estimator's whole-bit rating under the rule; `None` when the library reports no bound.
pub fn rated_bits(s: &Settings, rule: Rule) -> Option<f64> {
    let b = security(s);
    match rule { Rule::ListDecoding => b.list_decoding, Rule::UniqueDecoding => Some(b.unique_decoding) }
}

/// Why a grid point has no setting for a target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoFit { TargetNotReachedWithin400Queries, HidingFloorNotMetAtAnyHeight, GrindingLimit }

impl NoFit {
    /// The key used in the search file's `not_fitted`.
    pub fn key(self) -> &'static str {
        match self {
            NoFit::TargetNotReachedWithin400Queries => "target_not_reached_within_400_queries",
            NoFit::HidingFloorNotMetAtAnyHeight => "hiding_floor_not_met_at_any_height",
            NoFit::GrindingLimit => "grinding_limit",
        }
    }
}

/// The setting with the fewest queries that reaches `t`, at the lowest trace height (7 to 9) whose
/// size satisfies the hiding floor for that query count. The rating is computed at the final height.
pub fn fit(point: &Settings, t: Target) -> Result<Settings, NoFit> {
    if [point.batch_pow_bits, point.commit_pow_bits, point.query_pow_bits, point.ood_pow_bits]
        .iter().any(|&b| b > 19) { return Err(NoFit::GrindingLimit); }
    let mut reached = false;
    for log_height in 7..=9 {
        let at = |num_queries| Settings { log_height, num_queries, ..point.clone() };
        let reaches = |q| rated_bits(&at(q), t.rule).is_some_and(|b| b >= t.bits as f64);
        if !reaches(400) { continue; }
        reached = true;
        // smallest q in 1..=400 with reaches(q); the rating is non-decreasing in q
        let (mut lo, mut hi) = (1, 400);
        while lo < hi {
            let mid = (lo + hi) / 2;
            if reaches(mid) { hi = mid } else { lo = mid + 1 }
        }
        let s = at(lo);
        if (1usize << log_height) >= s.hiding_floor() {
            return if s.grinding_work_log2() <= 20.0 { Ok(s) } else { Err(NoFit::GrindingLimit) };
        }
    }
    Err(if reached { NoFit::HidingFloorNotMetAtAnyHeight } else { NoFit::TargetNotReachedWithin400Queries })
}
