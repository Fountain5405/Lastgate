//! The Compiler 1 verifier (spec 3.12, steps 0-9) and the replay it shares with the prover.
use crate::error::Reject;
use crate::field::{Ext, I, K, K256};
use crate::layer::{LayersOut, MulCons, layers_verify, ser};
use crate::layout::{AffineMaps, Public, PublicParts, affine_maps};
use crate::lcs::{Constraint, lcs_verify};
use crate::linearize::{lcs_statement, lin_verify};
use crate::merge::{MergeClaim, MergeOpts, d3a_claims, merge_verify_claims, tx_claims};
use crate::merkle::{Digest, path_len};
use crate::params::{HEAD, M_LCS, ParamError, ParamSet, Proto};
use crate::product::{PcOut, Table, pc_verify};
use crate::proof::{Proof, Rd, parse_fixed_ext};
use crate::ringswitch::rs_verify;
use crate::sumcheck::TraceAlloc;
use crate::transcript::{Transcript, label};

/// `ps` is `ParamSet::new` of its own five values (1.4); the public entries accept nothing else.
pub(crate) fn canonical(ps: &ParamSet) -> Result<(), ParamError> {
    match ParamSet::new(ps.variant(), ps.shape.n, ps.shape.phi, ps.n_leaves, ps.s) {
        Ok(c) if c == *ps => Ok(()),
        _ => Err(ParamError::NotCanonical),
    }
}

/// `ps` is `ParamSet::plain256` of its own five values.
pub(crate) fn canonical_plain(ps: &ParamSet) -> Result<(), ParamError> {
    match ParamSet::plain256(ps.variant(), ps.shape.n, ps.shape.phi, ps.n_leaves, ps.s) {
        Ok(c) if c == *ps => Ok(()),
        _ => Err(ParamError::NotCanonical),
    }
}

/// `ps` is `ParamSet::tx` of its own (phi, N, s) (1.4) with phi in {3, 4}, the shapes measured end to end (final review M1);
/// gates on the mode, never on the field width.
pub(crate) fn canonical_tx(ps: &ParamSet) -> Result<(), ParamError> {
    match ParamSet::tx(ps.shape.phi, ps.n_leaves, ps.s) {
        Ok(c) if matches!(ps.shape.phi, 3 | 4) && ps.proto == Proto::Tx && c == *ps => Ok(()),
        _ => Err(ParamError::NotCanonical),
    }
}

/// n pairs, checked before anything hashes or serializes `public`.
pub(crate) fn public_ok(ps: &ParamSet, public: &Public) -> bool {
    public.y0.len() == ps.shape.n && public.y1.len() == ps.shape.n
}

/// What both cores need: the parameters, the affine maps, the public parts and the transcript after INIT.
pub(crate) struct Ctx<'a> {
    pub ps: &'a ParamSet,
    pub maps: &'a AffineMaps,
    pub parts: PublicParts,
    /// After INIT.
    pub tr0: Transcript,
    /// The transaction mode: the product table and the rows where b_X, b_Y, b_Z are 1 (3.7b runs after the layers).
    pub product: Option<(&'a Table, [Vec<usize>; 3])>,
}

/// The merge claims: D3a's two, or the five of 3.9 when the product check ran. The one place the list is built.
pub(crate) fn claims_of<'a, E: Ext>(ctx: &'a Ctx, lay: &'a LayersOut<E>, pc: Option<&'a PcOut<E>>) -> Vec<MergeClaim<'a, E>> {
    match (&ctx.product, pc) {
        (Some((table, b)), Some(pc)) => tx_claims(&ctx.ps.shape, ctx.maps, table, &ctx.parts, b, lay, pc).into(),
        (None, None) => d3a_claims(&ctx.ps.shape, ctx.maps, &ctx.parts, lay).into(),
        _ => unreachable!("product data and the product-check output come together (replay_core and commit_core)"),
    }
}

/// (M_0) .. (M_{D-1}), then (M_P) in the transaction mode: m products.
pub(crate) fn mults_of<E: Ext>(lay: &LayersOut<E>, pc: Option<&PcOut<E>>) -> Vec<MulCons<E>> {
    lay.mults.iter().cloned().chain(pc.map(|p| p.mul.clone())).collect()
}

/// D3a's context; `public_ok` must hold.
pub(crate) fn d3a_ctx<'a>(ps: &'a ParamSet, public: &Public, maps: &'a AffineMaps) -> Ctx<'a> {
    Ctx { ps, maps, parts: PublicParts::d3a(public), tr0: Transcript::init(ps, public), product: None }
}

/// Steps 2 and 3 of 3.12 after INIT: ABSORB(ROOT), Gamma = CHAL(GAMMA) (eta_decs n_tot elements of I).
pub(crate) fn begin(ctx: &Ctx, root: &Digest) -> (Transcript, Vec<I>) {
    let mut tr = ctx.tr0.clone();
    tr.absorb(label::ROOT, root);
    let mut s = tr.chal(label::GAMMA);
    let gamma = (0..ctx.ps.eta_decs * ctx.ps.n_tot()).map(|_| s.i()).collect();
    (tr, gamma)
}

/// gamma_lcs = CHAL(LCS_GAMMA), the four constraint weights (3.12 step 7).
pub(crate) fn lcs_gammas<E: Ext>(tr: &Transcript) -> Vec<E> {
    tr.chal(label::LCS_GAMMA).exts(M_LCS)
}

/// ABSORB(LCS_Q, Q); E = CHAL(OPEN).
pub(crate) fn open_set<E: Ext>(ps: &ParamSet, tr: &mut Transcript, q: &[E]) -> Vec<usize> {
    assert!(ps.field_ok::<E>(), "challenge field does not match the mode");
    tr.absorb(label::LCS_Q, &ser(q));
    tr.chal(label::OPEN).leaf_set(ps.n_leaves, ps.s_prime)
}

pub(crate) struct Replay<E: Ext = K> {
    /// After ABSORB(LIN_V).
    pub tr: Transcript,
    pub decs_gamma: Vec<I>,
    pub cs: [Constraint<E>; 4],
    pub rho_tail: Vec<E>,
    /// The merge gammas.
    pub gammas: Vec<E>,
}

/// Steps 2-7 of the verifier: every transcript operation and the four LCS constraints.
pub(crate) fn replay_core<E: Ext>(ctx: &Ctx, p: &Proof<E>, opts: &MergeOpts) -> Result<Replay<E>, Reject> {
    let (ps, sh) = (ctx.ps, &ctx.ps.shape);
    if !ps.field_ok::<E>() {
        return Err(Reject::Length);
    }
    let (mut tr, decs_gamma) = begin(ctx, p.decs_root());
    tr.absorb(label::HR, &p.h_r);
    let mut alloc = TraceAlloc::default();
    let lay = layers_verify(&mut tr, sh, p.m_out, &p.layers, &mut alloc)?;
    let pc = match &ctx.product {
        Some(_) => Some(pc_verify(&mut tr, p.pc.as_ref().ok_or(Reject::Length)?, &mut alloc)?),
        None => None,
    };
    let claims = claims_of(ctx, &lay, pc.as_ref());
    let mo = merge_verify_claims(&mut tr, sh.l_w, sh.l_star, &claims, &p.merge, &mut alloc, opts)?;
    let rs = rs_verify(&mut tr, sh, &p.rs, mo.a_tilde, &mo.chat3, &mo.rho_w, &mut alloc)?;
    let lin = lin_verify(&mut tr, &mults_of(&lay, pc.as_ref()), &p.lin, &mut alloc)?;
    Ok(Replay { tr, decs_gamma, cs: lcs_statement(ps, &rs, &lin), rho_tail: mo.rho_w[HEAD..].to_vec(), gammas: mo.gammas })
}

pub(crate) fn verify_core<E: Ext>(ctx: &Ctx, proof: &[u8], opts: &MergeOpts) -> Result<(), Reject> {
    let ps = ctx.ps;
    let (mut p, rest) = parse_fixed_ext::<E>(ps, proof)?;
    let mut rep = replay_core(ctx, &p, opts)?;
    let gammas = lcs_gammas::<E>(&rep.tr);
    let e = open_set(ps, &mut rep.tr, &p.q);
    let a_mt = path_len(ps.log_leaves(), &e);
    if rest.len() != 32 * a_mt {
        return Err(Reject::Length);
    }
    let mut rd = Rd(rest);
    p.open.decs.siblings = (0..a_mt).map(|_| rd.digest()).collect::<Result<_, _>>()?;
    lcs_verify(ps, p.decs_root(), &rep.decs_gamma, &p.h_r, &gammas, &rep.cs, &p.q, &e, &p.open).then_some(()).ok_or(Reject::Opening)
}

fn verify_impl<E: Ext>(ps: &ParamSet, public: &Public, proof: &[u8], opts: &MergeOpts, forced: bool) -> Result<(), Reject> {
    if !forced {
        (if E::BYTES == 16 { canonical(ps) } else { canonical_plain(ps) }).map_err(Reject::Params)?;
    }
    if !public_ok(ps, public) {
        return Err(Reject::Public);
    }
    let maps = affine_maps(&ps.shape);
    verify_core::<E>(&d3a_ctx(ps, public, &maps), proof, opts)
}

/// Spec 3.12 verifier. Never panics, whatever the bytes.
pub fn verify(ps: &ParamSet, public: &Public, proof: &[u8]) -> Result<(), Reject> {
    verify_impl::<K>(ps, public, proof, &MergeOpts::default(), false)
}

/// The plain mode's verifier (D3b spec 11): the same checks at K256 under `ParamSet::plain256`. Never panics.
pub fn verify_plain(ps: &ParamSet, public: &Public, proof: &[u8]) -> Result<(), Reject> {
    verify_impl::<K256>(ps, public, proof, &MergeOpts::default(), false)
}

#[derive(Clone, Debug)]
pub struct ProofInfo<E: Ext = K> {
    pub a_mt: usize,
    pub leaf_set: Vec<usize>,
    pub ctrs: Vec<u8>,
    pub rho_tail: Vec<E>,
    /// The merge gammas, CHAL(MERGE_GAMMA).
    pub gammas: Vec<E>,
}

/// The set E, the counters, the ring-switching tail challenges and the merge gammas of a proof whose fixed part
/// replays. Does not check the length or the opening.
pub(crate) fn inspect_core<E: Ext>(ctx: &Ctx, proof: &[u8]) -> Option<ProofInfo<E>> {
    let (p, _) = parse_fixed_ext::<E>(ctx.ps, proof).ok()?;
    let mut rep = replay_core(ctx, &p, &MergeOpts::default()).ok()?;
    let leaf_set = open_set(ctx.ps, &mut rep.tr, &p.q);
    Some(ProofInfo { a_mt: path_len(ctx.ps.log_leaves(), &leaf_set), leaf_set, ctrs: p.merge.ctrs, rho_tail: rep.rho_tail, gammas: rep.gammas })
}

/// The set E, the counters and the ring-switching tail challenges of a proof whose fixed part replays;
/// the same parameter gate as `verify`. Does not check the length or the opening.
pub fn inspect(ps: &ParamSet, public: &Public, proof: &[u8]) -> Option<ProofInfo> {
    canonical(ps).ok()?;
    public_ok(ps, public).then_some(())?;
    let maps = affine_maps(&ps.shape);
    inspect_core(&d3a_ctx(ps, public, &maps), proof)
}

/// `inspect` for the plain mode.
pub fn inspect_plain(ps: &ParamSet, public: &Public, proof: &[u8]) -> Option<ProofInfo<K256>> {
    canonical_plain(ps).ok()?;
    public_ok(ps, public).then_some(())?;
    let maps = affine_maps(&ps.shape);
    inspect_core(&d3a_ctx(ps, public, &maps), proof)
}

#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn verify_with_forced_parameters_TEST_ONLY(ps: &ParamSet, public: &Public, proof: &[u8]) -> Result<(), Reject> {
    verify_impl::<K>(ps, public, proof, &MergeOpts::default(), true)
}

#[cfg(feature = "test-instruments")]
#[derive(Clone, Debug, Default)]
pub struct VerifierHooks {
    pub skip_mg_ctr: bool,
}

#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn verify_with_hooks_TEST_ONLY(ps: &ParamSet, public: &Public, proof: &[u8], hooks: &VerifierHooks) -> Result<(), Reject> {
    verify_impl::<K>(ps, public, proof, &MergeOpts { skip_mg_ctr: hooks.skip_mg_ctr, ..Default::default() }, false)
}

#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn verify_plain_with_hooks_TEST_ONLY(ps: &ParamSet, public: &Public, proof: &[u8], hooks: &VerifierHooks) -> Result<(), Reject> {
    verify_impl::<K256>(ps, public, proof, &MergeOpts { skip_mg_ctr: hooks.skip_mg_ctr, ..Default::default() }, false)
}

/// (label, first 32 bytes) of every challenge of the verifier's transcript up to E, replayed with the
/// proof's own counters and no check of them. None if the fixed part does not parse or replay.
#[cfg(feature = "test-instruments")]
#[allow(non_snake_case)]
pub fn challenge_digests_TEST_ONLY(ps: &ParamSet, public: &Public, proof: &[u8]) -> Option<Vec<(u8, [u8; 32])>> {
    canonical(ps).ok()?;
    public_ok(ps, public).then_some(())?;
    let (p, _) = parse_fixed_ext::<K>(ps, proof).ok()?;
    let opts = MergeOpts { trust_ctrs: true, ..Default::default() };
    let maps = affine_maps(&ps.shape);
    let ctx = d3a_ctx(ps, public, &maps);
    let (r, log) = crate::transcript::record_challenges(|| {
        let mut rep = replay_core(&ctx, &p, &opts).ok()?;
        let _ = lcs_gammas::<K>(&rep.tr);
        open_set(ps, &mut rep.tr, &p.q);
        Some(())
    });
    r.map(|_| log)
}
