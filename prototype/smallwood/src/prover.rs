//! The prover of spec 3.9.
use crate::encoding::{build_w, row_vectors};
use crate::field::{Ext, F, K4, K5, rand_f};
use crate::lcs::{Constraint, LcsProver};
use crate::params::{Lambda, M_LCS, OMEGA, Params, TAU_PRIME};
use crate::proof::{Fixed, ser_ks, serialize};
use crate::sumcheck::{TraceMsgs, ip_constraints, ip_prove};
use crate::transcript::{Transcript, label};
use rand::{CryptoRng, Rng};
use sidecar::tx;

#[derive(Debug)]
pub enum ProveError {
    InvalidWitness(tx::Violation),
    BadParams,
}

/// The state after spec 3.9 step 10 (gammas derived, Q not yet computed).
pub(crate) struct Stage<K: Ext> {
    pub(crate) params: Params,
    pub(crate) lcs: LcsProver<K>,
    /// After HR and the sum-check messages; CHAL does not change it.
    pub(crate) tr: Transcript,
    pub(crate) gammas: Vec<K>,
    pub(crate) constraints: Vec<Constraint<K>>,
    pub(crate) root: Vec<u8>,
    pub(crate) h_r: Vec<u8>,
    pub(crate) msgs: TraceMsgs<K>,
}

/// Spec 3.9 steps 1 to 10, from the witness vector `w`. Nothing is checked here.
fn commit_stage<K: Ext, R: Rng + CryptoRng>(params: &Params, public: &tx::Public, w: &[F], rng: &mut R) -> Stage<K> {
    let t: Vec<K> = (0..TAU_PRIME)
        .map(|_| K::from_coords(&(0..K::ETA).map(|_| rand_f(rng)).collect::<Vec<F>>()))
        .collect();
    let mut u = w.to_vec();
    t.iter().for_each(|x| u.extend_from_slice(x.coords()));
    let mut tr = Transcript::init(params, public);
    let mut lcs = LcsProver::<K>::commit(params, &u, rng);
    let root = lcs.decs().root().to_vec();
    tr.absorb(label::ROOT, &root);
    let mut st = tr.chal(label::GAMMA);
    let gamma: Vec<F> = (0..params.eta_decs * params.n_tot()).map(|_| st.f()).collect();
    let h_r = lcs.decs().h_r(&gamma);
    tr.absorb(label::HR, &h_r);
    let mut replay = tr.clone();
    let msgs = ip_prove::<K>(&mut tr, &row_vectors(w), &t);
    let constraints = ip_constraints(&mut replay, &msgs, public);
    debug_assert!(tr == replay, "prover and verifier transcripts differ");
    let mut st = tr.chal(label::LCS_GAMMA);
    let gammas: Vec<K> = (0..M_LCS).map(|_| st.k()).collect();
    Stage { params: params.clone(), lcs, tr, gammas, constraints, root, h_r, msgs }
}

/// Spec 3.9 steps 11 and 12 from a given Q (d_q + 1 coefficients). Returns the proof and E.
/// Opens s' evaluations of every row; a second call on one commitment reveals more of the witness.
pub(crate) fn finish_stage<K: Ext>(c: &Stage<K>, q_coeffs: &[K]) -> (Vec<u8>, Vec<usize>) {
    let p = &c.params;
    assert_eq!(q_coeffs.len(), p.d_q() + 1);
    let mut tr = c.tr.clone();
    tr.absorb(label::LCS_Q, &ser_ks(q_coeffs));
    let e = tr.chal(label::OPEN).leaf_set(p.n_leaves(), p.s_prime);
    let o = c.lcs.open(&e);
    let fixed = Fixed {
        root: c.root.clone(),
        h_r: c.h_r.clone(),
        msgs: c.msgs.clone(),
        q: q_coeffs.to_vec(),
        rows_at_e: o.rows_at_e,
        md_at_e: o.decs.md_at_e,
        r_at_s: o.decs.r_at_s,
        tapes: o.decs.tapes,
    };
    (serialize(&fixed, &o.decs.siblings), e)
}

fn prove_k<K: Ext, R: Rng + CryptoRng>(params: &Params, public: &tx::Public, w: &[F], rng: &mut R) -> Vec<u8> {
    let c = commit_stage::<K, R>(params, public, w, rng);
    let q = c.lcs.q(&c.gammas, &c.constraints);
    finish_stage(&c, &q).0
}

fn prove_w<R: Rng + CryptoRng>(params: &Params, public: &tx::Public, w: &[F], rng: &mut R) -> Vec<u8> {
    match params.lambda {
        Lambda::L128 => prove_k::<K5, R>(params, public, w, rng),
        Lambda::L100 => prove_k::<K4, R>(params, public, w, rng),
    }
}

/// A forced s' is accepted here and fails closed: the verifier rejects such proofs (spec 1.4).
pub fn prove<R: Rng + CryptoRng>(
    params: &Params,
    public: &tx::Public,
    witness: &tx::Witness,
    rng: &mut R,
) -> Result<Vec<u8>, ProveError> {
    if params.validate().is_err() || params.vec_len != OMEGA + TAU_PRIME * params.lambda.eta() {
        return Err(ProveError::BadParams);
    }
    tx::check(public, witness).map_err(ProveError::InvalidWitness)?;
    Ok(prove_w(params, public, &build_w(public, witness), rng))
}

/// The honest procedure on a witness that `tx::check` may reject. Test instrument: it proves false statements.
#[cfg(feature = "test-instruments")]
pub fn prove_unchecked_for_tests<R: Rng + CryptoRng>(
    params: &Params,
    public: &tx::Public,
    witness: &tx::Witness,
    rng: &mut R,
) -> Vec<u8> {
    prove_w(params, public, &build_w(public, witness), rng)
}

/// The honest procedure on a given witness vector w (omega words). Test instrument: it proves false statements.
#[cfg(feature = "test-instruments")]
pub fn prove_w_for_tests<R: Rng + CryptoRng>(params: &Params, public: &tx::Public, w: &[F], rng: &mut R) -> Vec<u8> {
    prove_w(params, public, w, rng)
}

/// Test instrument: a commitment that can be finished more than once.
#[cfg(feature = "test-instruments")]
pub struct Committed<K: Ext>(pub(crate) Stage<K>);

/// Test instrument: spec 3.9 steps 1 to 10. Panics if `skip_check` is false and the witness fails `tx::check`.
#[cfg(feature = "test-instruments")]
pub fn prove_until_q<K: Ext, R: Rng + CryptoRng>(
    params: &Params,
    public: &tx::Public,
    witness: &tx::Witness,
    rng: &mut R,
    skip_check: bool,
) -> Committed<K> {
    if !skip_check {
        tx::check(public, witness).expect("witness fails tx::check");
    }
    Committed(commit_stage(params, public, &build_w(public, witness), rng))
}

/// Test instrument: spec 3.9 steps 11 and 12 from a given Q. Returns the proof and E.
///
/// WARNING: every call opens s' evaluations of every committed row. Calling this more than once on
/// one commitment reveals the witness (about (s + s') / s' calls suffice). Tests only.
#[cfg(feature = "test-instruments")]
pub fn finish_for_tests<K: Ext>(c: &Committed<K>, q_coeffs: &[K]) -> (Vec<u8>, Vec<usize>) {
    finish_stage(&c.0, q_coeffs)
}

/// Test instrument (d1-zk-test): `prove` with the challenges taken from `ch` instead of the hash
/// (interactive honest verifier). Every other step and check is the code of `prove`.
#[cfg(feature = "test-instruments")]
pub fn prove_with_challenges_for_tests<R: Rng + CryptoRng>(
    params: &Params,
    public: &tx::Public,
    witness: &tx::Witness,
    ch: &crate::transcript::Supplied,
    rng: &mut R,
) -> Result<Vec<u8>, ProveError> {
    crate::transcript::with_supplied_challenges(ch, || prove(params, public, witness, rng))
}
