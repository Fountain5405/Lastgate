//! The two-proof rule: a transaction carries a curve-family proof and a hash-family proof, and a ledger
//! accepts it only if both verify.
mod ledger;
mod tx;

pub use ledger::{Ledger, build_tx};
pub use tx::{Families, Reject, Transaction, check_curve_proof_only, check_proofs};
