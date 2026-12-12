//! One NON-zero-knowledge reading: the unchanged constraint table proved with Plonky3's multilinear
//! prover (`p3-multi-stark`, WHIR commitment), for a size comparison only. The JSON file is written
//! on every outcome; the exit code is non-zero unless the decoded proof verified.
use p3_field::BasedVectorSpace;
use p3_multi_stark::{
    MultiStarkProof, ProverInstance, ProverInstances, VerifierInstance, VerifierInstances, prove_with_security, setup,
    verify_with_security,
};
use p3_sumcheck::layout::Table;
use rand::SeedableRng;
use rand::rngs::{StdRng, SysRng};
use serde_json::{Map, Value, json};
use sidecar::air::SidecarAir;
use sidecar::hash::F;
use sidecar::multistark::{COLLISION_BITS, Config, EF, LOG_HEIGHT, PARAMS, TARGET_BITS, build, challenger, report};
use sidecar::testgen::random_tx;
use sidecar::trace::build_trace;

/// Grinding bits for the sumcheck, passed to both `prove_with_security` and `verify_with_security`.
const SUMCHECK_GRINDING_BITS: usize = 0;

fn run(doc: &mut Map<String, Value>) -> Result<(), String> {
    let mut rng = StdRng::try_from_rng(&mut SysRng).map_err(|e| format!("operating system randomness: {e}"))?;
    let (p, w) = random_tx(&mut rng);
    let public = p.to_values();
    let air = SidecarAir::new(LOG_HEIGHT);
    let trace = build_trace(&p, &w, LOG_HEIGHT);
    let (cfg, derived) = build::<EF>(&PARAMS, trace.width).map_err(|e| format!("configuration refused: {e:?}"))?;
    doc.insert("derived_parameters".into(), derived);
    // the report comes before any proving
    let rep = report(&cfg)?;
    let terms: Vec<_> = rep.terms().iter()
        .map(|t| json!({ "label": t.label, "component": t.component, "bits": t.bits.bits() })).collect();
    doc.insert("security_report".into(), json!({ "terms": terms, "unassessed_components": rep.unassessed_components(),
        "total_bits_johnson_bound": rep.security_bits() }));
    rep.require_security(TARGET_BITS).map_err(|e| format!("security report below target: {e:?}"))?;
    let (pk, vk) = setup(&cfg, &[&air], &mut challenger()).map_err(|e| format!("setup: {e:?}"))?;
    let proof = prove_with_security(
        &cfg,
        ProverInstances::new(vec![ProverInstance::new(&air, Table::new(trace.transpose()), &pk, &public)]),
        SUMCHECK_GRINDING_BITS,
        TARGET_BITS,
        &mut challenger(),
    )
    .map_err(|e| format!("prove failed: {e:?}"))?;
    let bytes = postcard::to_allocvec(&proof).map_err(|e| format!("serialize: {e}"))?;
    let (decoded, rest): (MultiStarkProof<Config<EF>>, &[u8]) =
        postcard::take_from_bytes(&bytes).map_err(|e| format!("proof does not decode: {e}"))?;
    if !rest.is_empty() { return Err("proof does not decode: trailing bytes".into()) }
    let verdict = verify_with_security(
        &cfg,
        VerifierInstances::new(vec![VerifierInstance::new(&air, &vk, LOG_HEIGHT, &public)]),
        &decoded,
        SUMCHECK_GRINDING_BITS,
        TARGET_BITS,
        &mut challenger(),
    );
    // the size of a proof that did not verify is not a result
    if verdict.is_ok() { doc.insert("proof_bytes".into(), bytes.len().into()); }
    doc.insert("public_bytes".into(), (public.len() * 4).into());
    doc.insert("verified".into(), verdict.is_ok().into());
    verdict.map_err(|e| format!("verification failed: {e:?}"))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let out = args.iter().position(|a| a == "--out").and_then(|i| args.get(i + 1)).unwrap_or_else(|| {
        eprintln!("usage: multistark_reading --out <file.json>");
        std::process::exit(64)
    });
    let mut doc = Map::new();
    doc.insert("label".into(), "NOT zero-knowledge; shape comparison only".into());
    doc.insert("plonky3_version".into(), "0.8.0".into());
    doc.insert("git_commit".into(), std::env::var("GIT_COMMIT").ok().into());
    doc.insert("threads".into(), 1.into());
    doc.insert("parallel_feature".into(), false.into());
    doc.insert("hash".into(), "Keccak-256 byte path (Merkle trees and transcript)".into());
    doc.insert("target_bits".into(), TARGET_BITS.into());
    doc.insert("settings".into(), json!({ "crate": "p3-multi-stark with WHIR", "log_trace_height": LOG_HEIGHT,
        "challenge_field_degree": <EF as BasedVectorSpace<F>>::DIMENSION,
        "sumcheck_grinding_bits": SUMCHECK_GRINDING_BITS, "folding_factor": PARAMS.folding, "starting_log_inv_rate": PARAMS.log_inv_rate,
        "per_term_security_bits": PARAMS.term_bits, "soundness_type": "JohnsonBound (the library's no-conjecture setting)",
        "pow_bits_budget_per_site": PARAMS.pow_bits, "collision_resistance_bits": COLLISION_BITS }));
    let result = run(&mut doc);
    if let Err(e) = &result {
        eprintln!("{e}");
        doc.insert("error".into(), e.clone().into());
        doc.entry("verified").or_insert(false.into());
    }
    std::fs::write(out, serde_json::to_string_pretty(&Value::Object(doc)).unwrap())
        .unwrap_or_else(|e| panic!("writing {out}: {e}"));
    std::process::exit(if result.is_ok() { 0 } else { 2 })
}
