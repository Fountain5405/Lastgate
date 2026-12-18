//! The verifier of spec 3.9. Returns `Err` on any input; never panics.
use crate::field::{Ext, F, K4, K5};
use crate::lcs::{LcsOpening, lcs_verify};
use crate::decs::DecsOpening;
use crate::merkle::path_len;
use crate::params::{Lambda, M_LCS, OMEGA, Params, TAU_PRIME};
use crate::proof::{Fixed, ser_ks, parse_fixed};
pub use crate::proof::Reject;
use crate::sumcheck::ip_constraints;
use crate::transcript::{Transcript, label};
use crate::lcs::Constraint;
use sidecar::tx;

pub struct ProofInfo {
    pub a_mt: usize,
    pub leaf_set: Vec<usize>,
}

struct Replay<'a, K: Ext> {
    fixed: Fixed<K>,
    rest: &'a [u8],
    decs_gamma: Vec<F>,
    gammas: Vec<K>,
    constraints: Vec<Constraint<K>>,
    e: Vec<usize>,
    a_mt: usize,
}

/// Steps 0 to 7 up to E and a_MT(E); the proof length is not yet compared.
fn replay<'a, K: Ext>(params: &Params, public: &tx::Public, proof: &'a [u8]) -> Result<Replay<'a, K>, Reject> {
    if params.validate().is_err()
        || params.vec_len != OMEGA + TAU_PRIME * params.lambda.eta()
        || K::ETA != params.lambda.eta()
    {
        return Err(Reject::Params);
    }
    if public.nf[0] == public.nf[1] {
        return Err(Reject::EqualMarkers);
    }
    let (fixed, rest) = parse_fixed::<K>(params, proof)?;
    let mut tr = Transcript::init(params, public);
    tr.absorb(label::ROOT, &fixed.root);
    let mut st = tr.chal(label::GAMMA);
    let decs_gamma: Vec<F> = (0..params.eta_decs * params.n_tot()).map(|_| st.f()).collect();
    tr.absorb(label::HR, &fixed.h_r);
    let constraints = ip_constraints(&mut tr, &fixed.msgs, public);
    let mut st = tr.chal(label::LCS_GAMMA);
    let gammas: Vec<K> = (0..M_LCS).map(|_| st.k()).collect();
    tr.absorb(label::LCS_Q, &ser_ks(&fixed.q));
    let e = tr.chal(label::OPEN).leaf_set(params.n_leaves(), params.s_prime);
    let a_mt = path_len(params.log_n, &e);
    Ok(Replay { fixed, rest, decs_gamma, gammas, constraints, e, a_mt })
}

fn verify_k<K: Ext>(params: &Params, public: &tx::Public, proof: &[u8]) -> Result<(), Reject> {
    let r = replay::<K>(params, public, proof)?;
    if proof.len() != params.proof_len(r.a_mt) {
        return Err(Reject::Length);
    }
    let siblings: Vec<Vec<u8>> = r.rest.chunks_exact(params.lambda.digest_len()).map(<[u8]>::to_vec).collect();
    let f = r.fixed;
    let opening = LcsOpening {
        rows_at_e: f.rows_at_e,
        decs: DecsOpening { md_at_e: f.md_at_e, r_at_s: f.r_at_s, tapes: f.tapes, siblings },
    };
    let ok = lcs_verify::<K>(
        params, &f.root, &r.decs_gamma, &f.h_r, &r.gammas, &r.constraints, &f.q, &r.e, &opening,
    );
    if ok { Ok(()) } else { Err(Reject::Opening) }
}

fn verify_any(params: &Params, public: &tx::Public, proof: &[u8]) -> Result<(), Reject> {
    match params.lambda {
        Lambda::L128 => verify_k::<K5>(params, public, proof),
        Lambda::L100 => verify_k::<K4>(params, public, proof),
    }
}

/// `Params::new(params.lambda, params.n_leaves(), params.s) == params`, the only sets a verifier accepts.
fn is_real(params: &Params) -> bool {
    // log_n is range-checked first so that `n_leaves()` cannot overflow on a hand-built set.
    (10..=16).contains(&params.log_n)
        && matches!(Params::new(params.lambda, params.n_leaves(), params.s), Ok(ref p) if p == params)
}

/// Test instrument (spec 1.4): the same verifier without the parameter-set check, for `Params::custom`.
#[cfg(feature = "test-instruments")]
pub fn verify_custom_params_for_tests(params: &Params, public: &tx::Public, proof: &[u8]) -> Result<(), Reject> {
    verify_any(params, public, proof)
}

/// Test instrument (d1-zk-test): `verify_custom_params_for_tests` with the challenges taken from
/// `ch` instead of the hash (interactive honest verifier). Every other step and check is unchanged.
#[cfg(feature = "test-instruments")]
pub fn verify_with_challenges_for_tests(
    params: &Params,
    public: &tx::Public,
    proof: &[u8],
    ch: &crate::transcript::Supplied,
) -> Result<(), Reject> {
    crate::transcript::with_supplied_challenges(ch, || verify_any(params, public, proof))
}

/// Test instrument: (label, digest) of every challenge the verifier derives from (params, public,
/// proof bytes), in order, or `None` if the replay stops early. It checks nothing else.
#[cfg(feature = "test-instruments")]
pub fn challenge_digests(params: &Params, public: &tx::Public, proof: &[u8]) -> Option<Vec<(u8, Vec<u8>)>> {
    let (ok, log) = crate::transcript::record_challenges(|| match params.lambda {
        Lambda::L128 => replay::<K5>(params, public, proof).is_ok(),
        Lambda::L100 => replay::<K4>(params, public, proof).is_ok(),
    });
    ok.then_some(log)
}

/// Accepts only a parameter set equal to `Params::new(params.lambda, params.n_leaves(), params.s)`; otherwise `Reject::Params`.
pub fn verify(params: &Params, public: &tx::Public, proof: &[u8]) -> Result<(), Reject> {
    if !is_real(params) {
        return Err(Reject::Params);
    }
    verify_any(params, public, proof)
}

/// E and a_MT for the measurement program; `None` on any malformed input or a parameter set that
/// `verify` would not accept. Skips the final checks: it does not say a proof is valid.
pub fn inspect(params: &Params, public: &tx::Public, proof: &[u8]) -> Option<ProofInfo> {
    if !is_real(params) {
        return None;
    }
    let go = |a_mt: usize, e: Vec<usize>| ProofInfo { a_mt, leaf_set: e };
    match params.lambda {
        Lambda::L128 => replay::<K5>(params, public, proof).ok().map(|r| go(r.a_mt, r.e)),
        Lambda::L100 => replay::<K4>(params, public, proof).ok().map(|r| go(r.a_mt, r.e)),
    }
}
