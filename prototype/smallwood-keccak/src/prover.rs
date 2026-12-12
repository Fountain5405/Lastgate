//! The Compiler 1 prover (D3a 3.12 steps 1-11, restart of step 7 per 4.4; D3b 3.12 has steps 1-12 with the restart at step 8).
use crate::decs::DecsOpening;
use crate::error::ProveError;
use crate::field::{Ext, I, K, K256};
use crate::layer::{layers_prove, layers_verify};
use crate::layout::{Public, Witness, affine_maps, check, layer_values, pack, trace, w_star_ext, witness_bits};
use crate::lcs::{Constraint, LcsOpening, LcsProver};
use crate::linearize::{build_u, lcs_statement, lin_prove, lin_verify};
use crate::merge::{MergeOpts, merge_prove_claims, merge_verify_claims};
use crate::params::{HEAD, ParamSet};
use crate::product::{columns, pc_prove_with, pc_verify};
use crate::proof::{Proof, serialize};
use crate::ringswitch::{rs_prove, rs_verify};
use crate::sumcheck::TraceAlloc;
use crate::transcript::{Transcript, label};
use crate::verifier::{Ctx, begin, canonical, canonical_plain, claims_of, d3a_ctx, lcs_gammas, mults_of, open_set, public_ok};
use rand::{CryptoRng, Rng};

/// A test-only prover deviation.
#[cfg(feature = "test-instruments")]
#[derive(Clone, Debug, Default)]
pub enum Tamper {
    #[default]
    None,
    /// Flip bit p of w (before w*); the layer tables stay those of the honest trace.
    WitnessBit(usize),
    /// Flip slot `slot` of V_j in the prover's layer tables.
    LayerBit { j: usize, slot: usize },
}

/// Per attempt, the serialized masks and the serialized t (test-only record of what each restart drew).
#[cfg(feature = "test-instruments")]
pub type AttemptLog = std::sync::Arc<std::sync::Mutex<Vec<(Vec<u8>, Vec<u8>)>>>;

/// Test-only prover deviations.
#[cfg(feature = "test-instruments")]
#[derive(Clone, Debug, Default)]
pub struct ProverHooks {
    /// Filled with (masks, t) of every attempt, restarts included.
    pub attempt_log: Option<AttemptLog>,
    pub skip_check: bool,
    pub tamper: Tamper,
    pub second_accepted_in: Option<usize>,
    pub skip_mg_ctr: bool,
    /// The first this many attempts end in a merge restart (the first tail round's search runs and fails, then the merge restarts).
    pub force_restarts: usize,
    /// Transaction mode, 8.7 item 4: m_X and m_Y carry the delta that makes (M_P) true.
    pub pc_delta: bool,
}

/// Without the feature the struct is empty and every method is the honest choice.
#[cfg(not(feature = "test-instruments"))]
#[derive(Default)]
pub(crate) struct ProverHooks;

impl ProverHooks {
    fn skip_check(&self) -> bool {
        #[cfg(feature = "test-instruments")]
        return self.skip_check;
        #[cfg(not(feature = "test-instruments"))]
        false
    }

    fn tamper(&self, _w_bits: &mut [bool], _layers: &mut [Vec<bool>]) {
        #[cfg(feature = "test-instruments")]
        match self.tamper {
            Tamper::None => {}
            Tamper::WitnessBit(p) => _w_bits[p] ^= true,
            Tamper::LayerBit { j, slot } => _layers[j][slot] ^= true,
        }
    }

    fn log_attempt<E: Ext>(&self, _masks: &[E], _t: &[E]) {
        #[cfg(feature = "test-instruments")]
        if let Some(log) = &self.attempt_log {
            log.lock().unwrap().push((crate::layer::ser(_masks), crate::layer::ser(_t)));
        }
    }

    fn pc_delta(&self) -> bool {
        #[cfg(feature = "test-instruments")]
        return self.pc_delta;
        #[cfg(not(feature = "test-instruments"))]
        false
    }

    fn merge_opts(&self, _restarts: usize) -> MergeOpts {
        #[cfg(feature = "test-instruments")]
        return MergeOpts {
            second_accepted_in: self.second_accepted_in,
            skip_mg_ctr: self.skip_mg_ctr,
            reject_all: _restarts < self.force_restarts,
            ..Default::default()
        };
        #[cfg(not(feature = "test-instruments"))]
        MergeOpts::default()
    }
}

/// Everything up to and including gamma_lcs (steps 2-10 before Q).
pub struct Committed<E: Ext = K> {
    ps: ParamSet,
    lcs: LcsProver,
    /// After ABSORB(LIN_V); CHAL(LCS_GAMMA) does not change the state, so this is also "after LCS_GAMMA".
    tr: Transcript,
    gammas: Vec<E>,
    cs: [Constraint<E>; 4],
    u: Vec<I>,
    /// The proof without Q and the opening.
    fixed: Proof<E>,
}

impl<E: Ext> Committed<E> {
    pub fn params(&self) -> &ParamSet {
        &self.ps
    }
    pub fn constraints(&self) -> &[Constraint<E>; 4] {
        &self.cs
    }
    pub fn u(&self) -> &[I] {
        &self.u
    }
    pub fn gammas(&self) -> &[E] {
        &self.gammas
    }
    /// The honest Q of 3.5.
    pub fn q(&self) -> Vec<E> {
        self.lcs.q(&self.gammas, &self.cs)
    }
}

/// The linearization; `unchecked` (test paths only) lets a false product through.
fn lin<E: Ext>(unchecked: bool, tr: &mut Transcript, mults: &[crate::layer::MulCons<E>], t: &[E], alloc: &mut TraceAlloc) -> crate::linearize::LinMsgs<E> {
    #[cfg(feature = "test-instruments")]
    if unchecked {
        return crate::linearize::lin_prove_unchecked_TEST_ONLY(tr, mults, t, alloc);
    }
    let _ = unchecked;
    lin_prove(tr, mults, t, alloc)
}

/// Steps 1-10 before Q, restarting from step 2 with fresh randomness (4.4); also the number of restarts.
/// The Forms and constraints come from the verifier functions run on a clone of the prover's transcript.
/// `layers` is V_0..V_D and `w_bits` the witness bits; the caller has checked the statement.
pub(crate) fn commit_core<E: Ext, R: Rng + CryptoRng>(
    ctx: &Ctx,
    layers: Vec<Vec<bool>>,
    w_bits: Vec<bool>,
    rng: &mut R,
    hooks: &ProverHooks,
    unchecked: bool,
) -> Result<(Committed<E>, usize), ProveError> {
    let (ps, sh) = (ctx.ps, &ctx.ps.shape);
    assert!(ps.field_ok::<E>(), "challenge field does not match the mode");
    let mut restarts = 0;
    loop {
        let masks: [E; 16] = std::array::from_fn(|_| E::random(rng));
        let t: Vec<E> = (0..sh.tau_prime).map(|_| E::random(rng)).collect();
        hooks.log_attempt(&masks, &t);
        let ws = w_star_ext(sh, &w_bits, &masks);
        let packed = pack(sh, &ws);
        let u = build_u(ps, &packed, &t);
        let mut lcs = LcsProver::commit(ps, &u, rng);
        let root = lcs.decs().root();
        let (mut tr, gamma) = begin(ctx, &root);
        let h_r = lcs.decs().h_r(&gamma);
        tr.absorb(label::HR, &h_r);
        let (mut tv, mut av, mut ap) = (tr.clone(), TraceAlloc::default(), TraceAlloc::default());
        let (m_out, layer_msgs, _) = layers_prove(&mut tr, sh, &layers, &t, &mut ap);
        let lay = layers_verify(&mut tv, sh, m_out, &layer_msgs, &mut av).expect("the prover's own layer messages replay");
        let pc = match &ctx.product {
            Some((table, b)) => {
                let Ok((msgs, _)) = pc_prove_with(&mut tr, &columns(table, b, &ws), &t, &mut ap, hooks.pc_delta()) else {
                    restarts += 1;
                    continue;
                };
                let out = pc_verify(&mut tv, &msgs, &mut av).expect("the prover's own product-check messages replay");
                Some((msgs, out))
            }
            None => None,
        };
        let pc_out = pc.as_ref().map(|p| &p.1);
        let claims = claims_of(ctx, &lay, pc_out);
        let opts = hooks.merge_opts(restarts);
        let Ok((merge, rho_w)) = merge_prove_claims(&mut tr, sh.l_w, &claims, &ws, &t, &mut ap, &opts) else {
            restarts += 1;
            continue;
        };
        let mo = merge_verify_claims(&mut tv, sh.l_w, sh.l_star, &claims, &merge, &mut av, &opts).expect("the prover's own merge messages replay");
        let rs_msgs = rs_prove(&mut tr, sh, &ws, &packed, &rho_w[HEAD..], &t, &mut ap);
        let rs = rs_verify(&mut tv, sh, &rs_msgs, mo.a_tilde, &mo.chat3, &mo.rho_w, &mut av).expect("the prover's own ring-switching messages replay");
        let mults = mults_of(&lay, pc_out);
        let lin_msgs = lin(unchecked, &mut tr, &mults, &t, &mut ap);
        let forms = lin_verify(&mut tv, &mults, &lin_msgs, &mut av).expect("the prover's own linearization messages replay");
        assert_eq!((tr.state(), ap.used()), (tv.state(), av.used()), "prover and verifier transcripts agree");
        let fixed = Proof {
            root,
            h_r,
            m_out,
            layers: layer_msgs,
            pc: pc.map(|p| p.0),
            merge,
            rs: rs_msgs,
            lin: lin_msgs,
            q: Vec::new(),
            open: LcsOpening { rows_at_e: Vec::new(), decs: DecsOpening { md_at_e: Vec::new(), r_at_s: Vec::new(), tapes: Vec::new(), siblings: Vec::new() } },
        };
        let gammas = lcs_gammas(&tr);
        let cs = lcs_statement(ps, &rs, &forms);
        return Ok((Committed { ps: ps.clone(), lcs, tr, gammas, cs, u, fixed }, restarts));
    }
}

/// Front end of `commit_core` for D3a's statement at either field: the checks, the trace, the layers and the witness bits.
fn commit<E: Ext, R: Rng + CryptoRng>(
    ps: &ParamSet,
    public: &Public,
    w: &Witness,
    rng: &mut R,
    hooks: &ProverHooks,
    unchecked: bool,
) -> Result<(Committed<E>, usize), ProveError> {
    let sh = &ps.shape;
    if !public_ok(ps, public) {
        return Err(ProveError::Public);
    }
    if !hooks.skip_check() && !check(public, w) {
        return Err(ProveError::InvalidWitness);
    }
    let tr0 = trace(public, w);
    let mut layers: Vec<Vec<bool>> = (0..=sh.d).map(|j| layer_values(sh, &tr0, j)).collect();
    let mut w_bits = witness_bits(sh, &tr0);
    hooks.tamper(&mut w_bits, &mut layers);
    let maps = affine_maps(sh);
    commit_core::<E, R>(&d3a_ctx(ps, public, &maps), layers, w_bits, rng, hooks, unchecked)
}

/// Steps 10 (from Q) and 11: ABSORB(LCS_Q, q), E = CHAL(OPEN), the openings, the bytes of 5.1.
pub(crate) fn finish<E: Ext>(c: &Committed<E>, q: &[E]) -> (Vec<u8>, Vec<usize>) {
    let mut tr = c.tr.clone();
    let e = open_set(&c.ps, &mut tr, q);
    let mut p = c.fixed.clone();
    p.q = q.to_vec();
    p.open = c.lcs.open(&e);
    (serialize(&p), e)
}

fn prove_impl<E: Ext, R: Rng + CryptoRng>(ps: &ParamSet, public: &Public, w: &Witness, rng: &mut R, hooks: &ProverHooks, unchecked: bool) -> Result<(Vec<u8>, usize), ProveError> {
    let (c, restarts) = commit::<E, R>(ps, public, w, rng, hooks, unchecked)?;
    Ok((finish(&c, &c.q()).0, restarts))
}

/// Spec 3.12 prover. `Err(Params(NotCanonical))` unless `ps` is `ParamSet::new` of its five values;
/// `Err(Public)` unless y0 and y1 both have n entries; `Err(InvalidWitness)` unless Keccak-f(y0 || x) starts with y1.
pub fn prove<R: Rng + CryptoRng>(ps: &ParamSet, public: &Public, w: &Witness, rng: &mut R) -> Result<Vec<u8>, ProveError> {
    canonical(ps).map_err(ProveError::Params)?;
    prove_impl::<K, R>(ps, public, w, rng, &ProverHooks::default(), false).map(|r| r.0)
}

/// The plain mode (D3b spec 11): D3a's statement with challenges in K256. `Err(Params(NotCanonical))` unless
/// `ps` is `ParamSet::plain256` of its five values; the other errors as `prove`.
pub fn prove_plain<R: Rng + CryptoRng>(ps: &ParamSet, public: &Public, w: &Witness, rng: &mut R) -> Result<Vec<u8>, ProveError> {
    canonical_plain(ps).map_err(ProveError::Params)?;
    prove_impl::<K256, R>(ps, public, w, rng, &ProverHooks::default(), false).map(|r| r.0)
}

/// Accepts a forced parameter set. Every path through the hooks uses the unchecked linearization, so a
/// false product (`Tamper::LayerBit`) still yields a proof; `WitnessBit` and `skip_check` give a false
/// merged claim (the products stay true) which only the LCS check catches.
#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn prove_with_hooks_TEST_ONLY<R: Rng + CryptoRng>(ps: &ParamSet, public: &Public, w: &Witness, rng: &mut R, hooks: &ProverHooks) -> Result<(Vec<u8>, usize), ProveError> {
    prove_impl::<K, R>(ps, public, w, rng, hooks, true)
}

/// `prove_with_hooks_TEST_ONLY` for the plain mode.
#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn prove_plain_with_hooks_TEST_ONLY<R: Rng + CryptoRng>(ps: &ParamSet, public: &Public, w: &Witness, rng: &mut R, hooks: &ProverHooks) -> Result<(Vec<u8>, usize), ProveError> {
    prove_impl::<K256, R>(ps, public, w, rng, hooks, true)
}

/// Panics if `public` has the wrong shape or the witness fails the check (unless `skip_check`).
#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn prove_until_q_TEST_ONLY<R: Rng + CryptoRng>(ps: &ParamSet, public: &Public, w: &Witness, rng: &mut R, skip_check: bool) -> Committed {
    let hooks = ProverHooks { skip_check, ..Default::default() };
    commit::<K, R>(ps, public, w, rng, &hooks, true).expect("prove_until_q: refused").0
}

/// The proof bytes for the given Q (any Q) and its set E.
#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn finish_TEST_ONLY<E: Ext>(c: &Committed<E>, q: &[E]) -> (Vec<u8>, Vec<usize>) {
    finish(c, q)
}
