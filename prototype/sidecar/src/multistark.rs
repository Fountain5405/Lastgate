//! Configuration of the non-hiding reading: Plonky3's multilinear prover (`p3-multi-stark`) with a
//! WHIR commitment over KoalaBear, Keccak-256 byte path for Merkle trees and transcript. Building the
//! configuration and the security report does no proving.
use crate::air::SidecarAir;
use crate::hash::F;
use p3_challenger::{HashChallenger, SerializingChallenger32};
use p3_dft::Radix2DFTSmallBatch;
use p3_field::{ExtensionField, TwoAdicField};
use p3_keccak::Keccak256Hash;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_multi_stark::config::MultiStarkConfig;
use p3_multi_stark::{MultiStarkSecurityReport, VerifierInstance, VerifierInstances, security_report, setup};
use p3_sumcheck::layout::{Layout, PrefixProver, Table, Witness};
use p3_symmetric::{CompressionFunctionFromHasher, SerializingHasher};
use p3_whir::{FoldingFactor, ProtocolParameters, SecurityAssumption, WhirConfig, WhirConfigError, WhirProver, WhirProverData};
use serde_json::{Value, json};

pub type ByteHash = Keccak256Hash;
pub type Mmcs = MerkleTreeMmcs<F, u8, SerializingHasher<ByteHash>, CompressionFunctionFromHasher<ByteHash, 2, 32>, 2, 32>;
pub type Challenger = SerializingChallenger32<F, HashChallenger<u8, ByteHash, 32>>;
pub type Pcs<EF> = WhirProver<EF, F, Radix2DFTSmallBatch<F>, Mmcs, Challenger, PrefixProver<F, EF>>;

pub const LOG_HEIGHT: usize = 7; // the smallest height the table supports
pub const TARGET_BITS: usize = 100;
pub const COLLISION_BITS: usize = 128; // Keccak-256 collision resistance

#[derive(Clone, Debug)]
pub struct Params {
    pub folding: usize,       // first-round folding factor; also the smallest table arity
    pub log_inv_rate: usize,
    pub term_bits: usize,     // WHIR target per error term
    pub pow_bits: usize,      // grinding budget per site
}

/// The parameters the binary uses.
/// Degree 8 challenge field (248 bits): no grinding is needed. 101 is the smallest per-term target
/// for which the library's own total reaches 100 bits (`tests/multistark.rs` pins that 100 falls short).
pub const PARAMS: Params = Params { folding: 4, log_inv_rate: 2, term_bits: 101, pow_bits: 0 };

/// The challenge field the binary uses.
pub type EF = p3_field::extension::BinomialExtensionField<F, 8>;

pub struct Config<EF: ExtensionField<F>> { pcs: Pcs<EF>, folding: usize }

impl<EF: ExtensionField<F> + TwoAdicField> MultiStarkConfig for Config<EF> {
    type Val = F;
    type Challenge = EF;
    type Challenger = Challenger;
    type Pcs = Pcs<EF>;
    fn pcs(&self) -> &Pcs<EF> { &self.pcs }
    fn collision_resistance_bits(&self) -> Option<usize> { Some(COLLISION_BITS) }
    fn min_num_variables(&self) -> usize { self.folding }
    fn build_witness(&self, tables: Vec<Table<F>>) -> Witness<F> {
        PrefixProver::<F, EF>::new_witness(tables, self.folding)
    }
    fn committed_table<'a>(&self, data: &'a WhirProverData<F, EF, Mmcs, PrefixProver<F, EF>>, i: usize) -> &'a Table<F> {
        data.table(i)
    }
}

pub fn challenger() -> Challenger { Challenger::from_hasher(vec![], ByteHash {}) }

/// The configuration for a trace of `2^LOG_HEIGHT` rows and `width` columns, and the parameters the
/// library derived from `p` (queries, grinding, folding schedule).
pub fn build<EF: ExtensionField<F> + TwoAdicField>(p: &Params, width: usize) -> Result<(Config<EF>, Value), WhirConfigError> {
    let folding_factor = FoldingFactor::Constant(p.folding);
    let vars = LOG_HEIGHT + width.next_power_of_two().ilog2() as usize;
    let schedule = folding_factor.compute_folding_schedule(vars).expect("folding schedule");
    let (mut rate, mut round_log_inv_rates) = (p.log_inv_rate, vec![]);
    for &f in &schedule[..schedule.len() - 1] {
        rate += f - 1;
        round_log_inv_rates.push(rate);
    }
    let params = ProtocolParameters {
        security_level: p.term_bits,
        pow_bits: p.pow_bits,
        round_log_inv_rates,
        folding_factor,
        soundness_type: SecurityAssumption::JohnsonBound,
        starting_log_inv_rate: p.log_inv_rate,
    };
    let whir = WhirConfig::<EF, F, Challenger>::new(vars, params)?;
    let rounds: Vec<Value> = whir.round_parameters().iter()
        .map(|r| json!({ "queries": r.num_queries, "grinding_bits_queries": r.pow_bits,
                         "grinding_bits_folding": r.folding_pow_bits, "ood_samples": r.ood_samples })).collect();
    let t = whir.terminal();
    // expected grinding work: one try costs 2^bits, summed over every grinding site
    let sites: Vec<usize> = [whir.starting_folding_pow_bits(), t.pow_bits, whir.final_folding_pow_bits()].into_iter()
        .chain(whir.round_parameters().iter().flat_map(|r| [r.pow_bits, r.folding_pow_bits])).collect();
    let work: f64 = sites.iter().filter(|&&b| b > 0).map(|&b| 2f64.powi(b as i32)).sum();
    let derived = json!({
        "stacked_num_variables": vars, "folding_schedule": whir.folding_schedule(), "rounds": rounds,
        "terminal": { "queries": t.num_queries, "grinding_bits": t.pow_bits },
        "starting_folding_grinding_bits": whir.starting_folding_pow_bits(),
        "final_folding_grinding_bits": whir.final_folding_pow_bits(),
        "commitment_ood_samples": whir.commitment_ood_samples(),
        "max_grinding_bits_at_one_site": sites.iter().copied().max().unwrap_or(0),
        "grinding_work_log2": if work > 0.0 { Value::from(work.log2()) } else { Value::Null },
    });
    let pcs = Pcs::<EF>::new(whir, Default::default(),
        Mmcs::new(SerializingHasher::new(ByteHash {}), CompressionFunctionFromHasher::new(ByteHash {}), 0));
    Ok((Config { pcs, folding: p.folding }, derived))
}

/// The library's security report for `SidecarAir` at `2^LOG_HEIGHT` rows under `cfg`. The AIR has no
/// preprocessed columns, so setup commits nothing and no trace is needed.
pub fn report<EF: ExtensionField<F> + TwoAdicField>(cfg: &Config<EF>) -> Result<MultiStarkSecurityReport, String> {
    let air = SidecarAir::new(LOG_HEIGHT);
    let (_, vk) = setup(cfg, &[&air], &mut challenger()).map_err(|e| format!("setup: {e:?}"))?;
    let public = [F::default(); 52]; // the report does not read the values
    let inst = VerifierInstances::new(vec![VerifierInstance::new(&air, &vk, LOG_HEIGHT, &public)]);
    security_report(cfg, &inst).map_err(|e| format!("security report: {e:?}"))
}
