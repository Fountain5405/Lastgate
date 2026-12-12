use crate::params::ParamError;
use crate::tx_ref::Violation;

#[derive(Debug, PartialEq, Eq)]
pub enum Reject {
    Params(ParamError),
    Public,
    Length,
    Counter,
    Opening,
    /// nf[0] == nf[1] (D3b 3.12 step 0).
    EqualMarkers,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ProveError {
    Params(ParamError),
    Public,
    InvalidWitness,
    /// The reference check of D3b 2.8 refused the transaction.
    Violation(Violation),
}
