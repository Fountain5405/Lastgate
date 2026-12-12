//! The transaction mode's prover and verifier (D3b spec 3.12): the D3a cores at K256 with the product check.
use crate::error::{ProveError, Reject};
use crate::field::K256;
use crate::layout::{layer_values, w_star_ext};
use crate::merge::MergeOpts;
use crate::params::ParamSet;
use crate::product::{b_rows, columns, failing_rows, table};
use crate::prover::{Committed, ProverHooks, commit_core, finish};
use crate::transcript::Transcript;
use crate::tx_layout::{Filling, fill, input_blocks, instance_failures, region_bits, tx_affine_maps, tx_parts, tx_trace, tx_witness_bits};
use crate::tx_ref::{TxPublic, TxWitness, check};
use crate::verifier::{Ctx, ProofInfo, canonical_tx, inspect_core, verify_core};
use rand::{CryptoRng, Rng};

/// Test-only prover deviations of the transaction mode.
#[cfg(feature = "test-instruments")]
#[derive(Clone, Debug, Default)]
pub struct TxHooks {
    pub skip_check: bool,
    /// 8.6 (c): the forced filling.
    pub filling: Option<Filling>,
    /// Filled with (masks, t) of every attempt.
    pub attempt_log: Option<crate::prover::AttemptLog>,
    /// 8.7 item 4.
    pub pc_delta: bool,
    pub second_accepted_in: Option<usize>,
    pub skip_mg_ctr: bool,
    pub force_restarts: usize,
}

/// Without the feature the struct is empty and every method is the honest choice.
#[cfg(not(feature = "test-instruments"))]
#[derive(Default)]
pub(crate) struct TxHooks;

impl TxHooks {
    fn skip_check(&self) -> bool {
        #[cfg(feature = "test-instruments")]
        return self.skip_check;
        #[cfg(not(feature = "test-instruments"))]
        false
    }

    fn filling(&self) -> Option<Filling> {
        #[cfg(feature = "test-instruments")]
        return self.filling.clone();
        #[cfg(not(feature = "test-instruments"))]
        None
    }

    fn prover(&self) -> ProverHooks {
        #[cfg(feature = "test-instruments")]
        return ProverHooks {
            skip_check: self.skip_check,
            second_accepted_in: self.second_accepted_in,
            skip_mg_ctr: self.skip_mg_ctr,
            force_restarts: self.force_restarts,
            pc_delta: self.pc_delta,
            attempt_log: self.attempt_log.clone(),
            ..Default::default()
        };
        #[cfg(not(feature = "test-instruments"))]
        ProverHooks::default()
    }
}

/// The message must fit u32 (4.1).
fn msg_ok(public: &TxPublic) -> bool {
    (public.msg.len() as u64) < 1 << 32
}

/// Steps 1-10 before Q (3.12). The statement checks of step 1 come first; then the trace, the layers and the witness bits.
fn commit_tx<R: Rng + CryptoRng>(
    ps: &ParamSet,
    public: &TxPublic,
    w: &TxWitness,
    rng: &mut R,
    hooks: &TxHooks,
    unchecked: bool,
) -> Result<(Committed<K256>, usize), ProveError> {
    let sh = &ps.shape;
    if !msg_ok(public) {
        return Err(ProveError::Public);
    }
    if !hooks.skip_check() {
        check(public, w).map_err(ProveError::Violation)?;
    }
    let forced = hooks.filling();
    let region = region_bits(&forced.clone().unwrap_or_else(|| fill(w)));
    let trace = tx_trace(&input_blocks(&region));
    let layers: Vec<Vec<bool>> = (0..=sh.d).map(|j| layer_values(sh, &trace, j)).collect();
    let w_bits = tx_witness_bits(sh, &region, &trace);
    if forced.is_none() && !hooks.skip_check() {
        // Step 1: every relation of 2.5 and every row of 2.7 holds on the honest filling.
        let ws = w_star_ext::<K256>(sh, &w_bits, &[K256::ZERO; 16]);
        assert!(instance_failures(sh, public, &ws).is_empty(), "an instance relation of 2.5 fails on the honest filling");
        assert!(failing_rows(&columns(table(), &b_rows(public.fee), &ws)).is_empty(), "a row of 2.7 fails on the honest filling");
    }
    let maps = tx_affine_maps(sh);
    let ctx = Ctx { ps, maps: &maps, parts: tx_parts(public), tr0: Transcript::init_tx(ps, public), product: Some((table(), b_rows(public.fee))) };
    commit_core::<K256, R>(&ctx, layers, w_bits, rng, &hooks.prover(), unchecked)
}

fn prove_impl<R: Rng + CryptoRng>(ps: &ParamSet, public: &TxPublic, w: &TxWitness, rng: &mut R, hooks: &TxHooks, unchecked: bool) -> Result<(Vec<u8>, usize), ProveError> {
    let (c, restarts) = commit_tx(ps, public, w, rng, hooks, unchecked)?;
    Ok((finish(&c, &c.q()).0, restarts))
}

/// Spec 3.12 prover. `Err(Params(NotCanonical))` unless `ps` is `ParamSet::tx` of its (phi, N, s); `Err(Public)` if
/// the message is 2^32 bytes or longer; `Err(Violation(v))` unless the reference check (2.8) returns Ok.
pub fn prove_tx<R: Rng + CryptoRng>(ps: &ParamSet, public: &TxPublic, w: &TxWitness, rng: &mut R) -> Result<Vec<u8>, ProveError> {
    canonical_tx(ps).map_err(ProveError::Params)?;
    prove_impl(ps, public, w, rng, &TxHooks::default(), false).map(|r| r.0)
}

/// Accepts a forced parameter set; the linearization is unchecked, so a false product still yields a proof.
#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn prove_tx_with_hooks_TEST_ONLY<R: Rng + CryptoRng>(ps: &ParamSet, public: &TxPublic, w: &TxWitness, rng: &mut R, hooks: &TxHooks) -> Result<(Vec<u8>, usize), ProveError> {
    prove_impl(ps, public, w, rng, hooks, true)
}

/// Everything up to Q; panics if the statement is refused.
#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn prove_tx_until_q_TEST_ONLY<R: Rng + CryptoRng>(ps: &ParamSet, public: &TxPublic, w: &TxWitness, rng: &mut R, hooks: &TxHooks) -> Committed<K256> {
    commit_tx(ps, public, w, rng, hooks, true).expect("prove_tx_until_q: refused").0
}

/// Steps 0 (after the markers) to 9 of 3.12; `forced` skips only the parameter gate of 1.4.
fn verify_impl(ps: &ParamSet, public: &TxPublic, proof: &[u8], opts: &MergeOpts, forced: bool) -> Result<(), Reject> {
    if public.nf[0] == public.nf[1] {
        return Err(Reject::EqualMarkers);
    }
    gate(ps, forced)?;
    if !msg_ok(public) {
        return Err(Reject::Public);
    }
    let maps = tx_affine_maps(&ps.shape);
    verify_core::<K256>(&tx_ctx(ps, public, &maps), proof, opts)
}

fn gate(ps: &ParamSet, forced: bool) -> Result<(), Reject> {
    if forced && ps.proto == crate::params::Proto::Tx {
        return Ok(());
    }
    canonical_tx(ps).map_err(Reject::Params)
}

fn tx_ctx<'a>(ps: &'a ParamSet, public: &TxPublic, maps: &'a crate::layout::AffineMaps) -> Ctx<'a> {
    Ctx { ps, maps, parts: tx_parts(public), tr0: Transcript::init_tx(ps, public), product: Some((table(), b_rows(public.fee))) }
}

/// Spec 3.12 verifier. Step 0 in this order: `EqualMarkers` if nf[0] = nf[1]; `Params(NotCanonical)`; `Public` if the
/// message is 2^32 bytes or longer. Never panics, whatever the bytes.
pub fn verify_tx(ps: &ParamSet, public: &TxPublic, proof: &[u8]) -> Result<(), Reject> {
    verify_impl(ps, public, proof, &MergeOpts::default(), false)
}

/// The set E, the counters, the tail challenges and the five gammas of a proof whose fixed part replays; the same gate
/// as `verify_tx`. Does not check the length or the opening.
pub fn inspect_tx(ps: &ParamSet, public: &TxPublic, proof: &[u8]) -> Option<ProofInfo<K256>> {
    (public.nf[0] != public.nf[1]).then_some(())?;
    canonical_tx(ps).ok()?;
    msg_ok(public).then_some(())?;
    let maps = tx_affine_maps(&ps.shape);
    inspect_core(&tx_ctx(ps, public, &maps), proof)
}

#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn verify_tx_with_hooks_TEST_ONLY(ps: &ParamSet, public: &TxPublic, proof: &[u8], hooks: &crate::verifier::VerifierHooks) -> Result<(), Reject> {
    verify_impl(ps, public, proof, &MergeOpts { skip_mg_ctr: hooks.skip_mg_ctr, ..Default::default() }, false)
}

#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn verify_tx_with_forced_parameters_TEST_ONLY(ps: &ParamSet, public: &TxPublic, proof: &[u8]) -> Result<(), Reject> {
    verify_impl(ps, public, proof, &MergeOpts::default(), true)
}
