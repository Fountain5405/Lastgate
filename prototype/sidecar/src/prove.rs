//! Prover, verifier and security rating: the AIR under Plonky3's univariate STARK with the hiding
//! FRI commitment, Keccak-256 Merkle trees (byte path) and a Keccak-256 transcript, over KoalaBear.
use crate::air::SidecarAir;
use crate::hash::F;
use crate::layout::WIDTH;
use crate::trace::build_trace;
use crate::tx::{Public, Witness};
use p3_challenger::{HashChallenger, SerializingChallenger32};
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::extension::{BinomialExtensionField, QuinticTrinomialExtensionField};
use p3_field::{ExtensionField, PrimeCharacteristicRing, PrimeField32, TwoAdicField};
use p3_fri::{FriParameters, HidingFriPcs, fold_schedule};
use p3_keccak::Keccak256Hash;
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_symmetric::{CompressionFunctionFromHasher, SerializingHasher};
use p3_uni_stark::{
    AirLayout, ConjecturedSecurity, OpeningShape, ProvenSecurity, Proof, StarkConfig,
    StarkSecurityParams, prove, verify,
};
use rand::SeedableRng;
use rand::rngs::{StdRng, SysRng};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use std::panic::{AssertUnwindSafe, catch_unwind};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Ext { D4, D5, D8 }

impl Ext {
    pub fn degree(self) -> usize {
        match self { Ext::D4 => 4, Ext::D5 => 5, Ext::D8 => 8 }
    }

    /// `floor(degree * log2 p)` for the base field order `p`: the whole bits of the extension
    /// field's size, rounded down so the estimator can only under-rate (123, 154, 247).
    pub fn field_bits(self) -> usize {
        (self.degree() as f64 * f64::from(F::ORDER_U32).log2()).floor() as usize
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Settings {
    pub ext: Ext,
    pub log_height: usize,
    pub log_blowup: usize,
    pub log_final_poly_len: usize,
    pub max_log_arity: usize,
    pub num_queries: usize,
    pub batch_pow_bits: usize,
    pub commit_pow_bits: usize,
    pub query_pow_bits: usize,
    pub ood_pow_bits: usize,
}

#[derive(Debug)]
pub enum ProveError {
    HidingFloor { height: usize, needed: usize },
    /// The trace does not have `1 << log_height` rows (layout section 9).
    WrongHeight { expected: usize, got: usize },
    /// The trace does not have the table's width.
    WrongWidth { expected: usize, got: usize },
    UnsupportedExt,
    Library(String),
}

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict { Accept, Reject(String) }

#[derive(Clone, Debug, Serialize)]
pub struct SecurityBits {
    pub unique_decoding: f64,
    /// `None` (JSON `null`) means the library reported 0 bits for the list-decoding regime. That
    /// covers both "no list-decoding bound exists for these parameters" and "a bound of 0 bits":
    /// the library's `ProvenSecurity` holds a plain integer (it maps the absent bound to 0), so
    /// the two cannot be told apart here. Either way no list-decoding level can be claimed.
    pub list_decoding: Option<f64>,
    pub conjectured: f64,
}

pub const SUPPORTED_EXTS: &[Ext] = &[Ext::D4, Ext::D5, Ext::D8];

type D4 = BinomialExtensionField<F, 4>;
type D5 = QuinticTrinomialExtensionField<F>;
type D8 = BinomialExtensionField<F, 8>;

type Dft = Radix2DitParallel<F>;
type ByteHash = Keccak256Hash;
type FieldHash = SerializingHasher<ByteHash>;
type Compress = CompressionFunctionFromHasher<ByteHash, 2, 32>;
type ValMmcs = MerkleTreeHidingMmcs<F, u8, FieldHash, Compress, StdRng, 2, 32, 5>;
type ChallengeMmcs<Ch> = ExtensionMmcs<F, Ch, ValMmcs>;
type Challenger = SerializingChallenger32<F, HashChallenger<u8, ByteHash, 32>>;
type Pcs<Ch> = HidingFriPcs<F, Dft, ValMmcs, ChallengeMmcs<Ch>, StdRng>;
type Config<Ch> = StarkConfig<Pcs<Ch>, Ch, Challenger>;

/// The challenge fields the code is instantiated for.
trait Chal: ExtensionField<F> + TwoAdicField {}
impl<T: ExtensionField<F> + TwoAdicField> Chal for T {}

impl Settings {
    /// The brief's rule: `2 * (num_queries + degree * 2)`. The library's own rule is the same
    /// for this AIR (the trace is opened at two points, so the library requires N >= 2(q + 2D)).
    pub fn hiding_floor(&self) -> usize { 2 * (self.num_queries + self.ext.degree() * 2) }

    /// log2 of (2^batch + rounds * 2^commit + 2^query + 2^ood), a site with 0 bits counting 0.
    /// `NEG_INFINITY` when every site is off.
    pub fn grinding_work_log2(&self) -> f64 {
        let site = |bits: usize| if bits == 0 { 0.0 } else { 2f64.powi(bits as i32) };
        let total = site(self.batch_pow_bits)
            + self.fold_rounds() as f64 * site(self.commit_pow_bits)
            + site(self.query_pow_bits)
            + site(self.ood_pow_bits);
        total.log2()
    }

    /// Rows after the zero-knowledge doubling and the blow-up, times the main trace's columns plus
    /// one random codeword per extension degree.
    pub fn largest_matrix_elements(&self) -> u64 {
        (1u64 << (self.log_height + 1 + self.log_blowup)) * (WIDTH + self.ext.degree()) as u64
    }

    /// Commit-phase folding rounds: every committed matrix has height 2^(log_height + 1 + blowup).
    fn fold_rounds(&self) -> usize {
        if self.max_log_arity == 0 { return 0; }
        fold_schedule(&[self.log_height + 1 + self.log_blowup], self.log_blowup + self.log_final_poly_len,
                      self.max_log_arity).len()
    }
}

/// One `FriParameters` literal for the prover (with the Merkle type) and the estimator (with `()`).
fn fri_params<M>(s: &Settings, mmcs: M) -> FriParameters<M> {
    FriParameters {
        log_blowup: s.log_blowup,
        log_final_poly_len: s.log_final_poly_len,
        max_log_arity: s.max_log_arity,
        num_queries: s.num_queries,
        batch_proof_of_work_bits: s.batch_pow_bits,
        commit_proof_of_work_bits: s.commit_pow_bits,
        query_proof_of_work_bits: s.query_pow_bits,
        mmcs,
    }
}

/// A fresh configuration. `salt_rng` feeds the Merkle salts, `pcs_rng` the commitment's masks.
fn config<Ch: Chal>(s: &Settings, salt_rng: StdRng, pcs_rng: StdRng) -> Config<Ch> {
    let byte_hash = ByteHash {};
    let val_mmcs = ValMmcs::new(FieldHash::new(byte_hash), Compress::new(byte_hash), 0, salt_rng);
    let challenge_mmcs = ChallengeMmcs::<Ch>::new(val_mmcs.clone());
    let pcs = Pcs::<Ch>::new(Dft::default(), val_mmcs, fri_params(s, challenge_mmcs), s.ext.degree(), pcs_rng);
    Config::<Ch>::new(pcs, Challenger::from_hasher(vec![], byte_hash)).with_ood_proof_of_work_bits(s.ood_pow_bits)
}

fn prove_with<Ch: Chal>(s: &Settings, p: &Public, trace: RowMajorMatrix<F>, salt_rng: StdRng, pcs_rng: StdRng)
    -> Result<Vec<u8>, ProveError>
where Proof<Config<Ch>>: Serialize,
{
    let cfg = config::<Ch>(s, salt_rng, pcs_rng);
    let air = SidecarAir::new(s.log_height);
    let proof = prove(&cfg, &air, trace, &p.to_values()).map_err(|e| ProveError::Library(format!("{e:?}")))?;
    postcard::to_allocvec(&proof).map_err(|e| ProveError::Library(e.to_string()))
}

/// Decode, refusing trailing bytes.
fn decode<Ch: Chal>(bytes: &[u8]) -> Result<Proof<Config<Ch>>, String>
where Proof<Config<Ch>>: DeserializeOwned,
{
    let (proof, rest) = postcard::take_from_bytes(bytes).map_err(|e| format!("proof does not decode: {e}"))?;
    if rest.is_empty() { Ok(proof) } else { Err("proof does not decode: trailing bytes".into()) }
}

fn verify_with<Ch: Chal>(s: &Settings, p: &Public, bytes: &[u8]) -> Verdict
where Proof<Config<Ch>>: DeserializeOwned,
{
    let proof = match decode::<Ch>(bytes) { Ok(x) => x, Err(e) => return Verdict::Reject(e) };
    // The library takes the table height from the proof and the fixed selector columns repeat on a
    // taller table, so the height is checked here (layout section 9). The zero-knowledge doubling
    // adds one bit.
    if proof.degree_bits != s.log_height + 1 {
        return Verdict::Reject(format!(
            "table height mismatch: the proof has degree_bits {}, the settings need {} (log_height {} plus the zero-knowledge bit)",
            proof.degree_bits, s.log_height + 1, s.log_height));
    }
    // The verifier never commits, so neither generator is ever drawn from (the library reads them
    // only in commit and mask code); the seeds only let the configuration type be built.
    let cfg = config::<Ch>(s, StdRng::seed_from_u64(0), StdRng::seed_from_u64(0));
    match verify(&cfg, &SidecarAir::new(s.log_height), &proof, &p.to_values()) {
        Ok(()) => Verdict::Accept,
        Err(e) => Verdict::Reject(format!("verification failed: {e:?}")),
    }
}

/// Estimator input for exactly the configuration of `config`.
fn params<Ch: Chal>(s: &Settings) -> StarkSecurityParams {
    let fri = fri_params(s, ());
    let air = SidecarAir::new(s.log_height);
    let mut grinding = fri.grinding_sites();
    grinding.out_of_domain = s.ood_pow_bits;
    StarkSecurityParams::from_air::<F, Ch, _>(
        fri.security_regime(),
        &air,
        AirLayout::from_air::<F>(&air),
        TwoAdicMultiplicativeCoset::new(F::ONE, s.log_height).expect("log_height within two-adicity"),
        s.ext.field_bits(),
        128,
        2, // the AIR reads the current and the next row
        OpeningShape::hiding(s.ext.degree()),
        grinding,
    )
}

fn bits<Ch: Chal>(s: &Settings, degree_bits: usize) -> SecurityBits {
    let params = params::<Ch>(s);
    let proven = ProvenSecurity::compute_from_proof(degree_bits, &params);
    let conj = ConjecturedSecurity::compute_from_params(&params, degree_bits);
    SecurityBits {
        unique_decoding: proven.unique_decoding_bits as f64,
        list_decoding: (proven.list_decoding_bits > 0).then_some(proven.list_decoding_bits as f64),
        conjectured: conj.security_bits as f64,
    }
}

fn bits_of_proof<Ch: Chal>(s: &Settings, bytes: &[u8]) -> Option<SecurityBits>
where Proof<Config<Ch>>: DeserializeOwned,
{
    let proof = decode::<Ch>(bytes).ok()?;
    // the proof's degree_bits includes the zero-knowledge doubling
    (proof.degree_bits == s.log_height + 1).then(|| bits::<Ch>(s, proof.degree_bits))
}

/// Run the generic function for the chosen extension.
macro_rules! by_ext {
    ($ext:expr, $f:ident($($a:expr),*)) => {
        match $ext {
            Ext::D4 => $f::<D4>($($a),*),
            Ext::D5 => $f::<D5>($($a),*),
            Ext::D8 => $f::<D8>($($a),*),
        }
    };
}

fn check_floor(s: &Settings) -> Result<(), ProveError> {
    let height = 1usize.checked_shl(s.log_height as u32).unwrap_or(usize::MAX);
    let needed = s.hiding_floor();
    if height < needed { Err(ProveError::HidingFloor { height, needed }) } else { Ok(()) }
}

fn os_rng() -> Result<StdRng, ProveError> {
    StdRng::try_from_rng(&mut SysRng).map_err(|e| ProveError::Library(format!("operating system randomness: {e}")))
}

fn prove_trace_rngs(s: &Settings, p: &Public, trace: RowMajorMatrix<F>, salt: StdRng, pcs: StdRng)
    -> Result<Vec<u8>, ProveError>
{
    if !SUPPORTED_EXTS.contains(&s.ext) { return Err(ProveError::UnsupportedExt); }
    by_ext!(s.ext, prove_with(s, p, trace, salt, pcs))
}

pub fn prove_tx(s: &Settings, p: &Public, w: &Witness) -> Result<Vec<u8>, ProveError> {
    check_floor(s)?;
    let (salt, pcs) = (os_rng()?, os_rng()?);
    prove_trace_rngs(s, p, build_trace(p, w, s.log_height), salt, pcs)
}

pub fn prove_tx_with_seed(s: &Settings, p: &Public, w: &Witness, seed: u64) -> Result<Vec<u8>, ProveError> {
    check_floor(s)?;
    prove_trace_with_seed(s, p, build_trace(p, w, s.log_height), seed)
}

fn check_width(trace: &RowMajorMatrix<F>) -> Result<(), ProveError> {
    if trace.width != WIDTH { Err(ProveError::WrongWidth { expected: WIDTH, got: trace.width }) } else { Ok(()) }
}

pub fn prove_trace_with_seed(s: &Settings, p: &Public, trace: RowMajorMatrix<F>, seed: u64)
    -> Result<Vec<u8>, ProveError>
{
    check_floor(s)?;
    check_width(&trace)?;
    let (expected, got) = (1usize.checked_shl(s.log_height as u32).unwrap_or(usize::MAX), trace.height());
    if got != expected { return Err(ProveError::WrongHeight { expected, got }); }
    prove_trace_rngs(s, p, trace, StdRng::seed_from_u64(seed), StdRng::seed_from_u64(!seed))
}

/// Test-only: like `prove_trace_with_seed` but without the height check, so a test can build the
/// proof of a table of the wrong height that the verifier must reject.
#[doc(hidden)]
pub fn prove_trace_unchecked_height_with_seed(s: &Settings, p: &Public, trace: RowMajorMatrix<F>, seed: u64)
    -> Result<Vec<u8>, ProveError>
{
    check_floor(s)?;
    check_width(&trace)?;
    prove_trace_rngs(s, p, trace, StdRng::seed_from_u64(seed), StdRng::seed_from_u64(!seed))
}

pub fn verify_tx(s: &Settings, p: &Public, proof: &[u8]) -> Verdict {
    if p.nf[0] == p.nf[1] { return Verdict::Reject("the two markers are equal".into()); }
    if !SUPPORTED_EXTS.contains(&s.ext) { return Verdict::Reject("unsupported extension field".into()); }
    if !(7..=9).contains(&s.log_height) { return Verdict::Reject("settings: log_height must be 7, 8 or 9".into()); }
    catch_unwind(AssertUnwindSafe(|| by_ext!(s.ext, verify_with(s, p, proof)))).unwrap_or_else(|e| {
        let msg = e.downcast_ref::<&str>().map(|m| m.to_string())
            .or_else(|| e.downcast_ref::<String>().cloned()).unwrap_or_default();
        Verdict::Reject(format!("the library panicked: {msg}"))
    })
}

/// Plonky3's estimator for exactly the configuration `prove_tx` builds; `list_decoding` is `None`
/// when the library reports 0 bits for that regime. All three numbers are whole bits (the library
/// floors them).
pub fn security(s: &Settings) -> SecurityBits {
    by_ext!(s.ext, bits(s, s.log_height + 1))
}

pub fn security_of_proof(s: &Settings, proof: &[u8]) -> Option<SecurityBits> {
    if !SUPPORTED_EXTS.contains(&s.ext) { return None; }
    catch_unwind(AssertUnwindSafe(|| by_ext!(s.ext, bits_of_proof(s, proof)))).ok().flatten()
}
