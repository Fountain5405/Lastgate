//! Throwaway measurement: size of the hash-family transaction proof when compressed and when
//! re-proved inside a recursive "shrink" circuit with a smaller-proof FRI config.
//! None of the recursive layers uses zero_knowledge = true: their only witness is a proof that is
//! itself public, so there is nothing to hide.
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::io::Write;
use std::time::Instant;

use hashfam::{HashFamily, PoseidonTree, C, D, F};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::{CircuitConfig, CircuitData, CommonCircuitData, VerifierOnlyCircuitData};
use plonky2::fri::reduction_strategies::FriReductionStrategy;
use plonky2::plonk::proof::ProofWithPublicInputs;
use record::testkit::honest;
use record::Family;
use serde_json::{json, Value};

type Proof = ProofWithPublicInputs<F, C, D>;
const DEPTH: usize = 32;

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn sweep(name: &str, rate_bits: usize, queries: usize) -> (String, CircuitConfig) {
    let mut c = CircuitConfig::standard_recursion_config();
    c.fri_config.rate_bits = rate_bits;
    c.fri_config.num_query_rounds = queries;
    (name.into(), c)
}

/// Compress, check the compressed proof verifies and decompresses to the same proof; return its size.
fn compressed_len(data: &CircuitData<F, C, D>, p: &Proof) -> anyhow::Result<usize> {
    let c = data.compress(p.clone())?;
    data.verify_compressed(c.clone())?;
    anyhow::ensure!(data.decompress(c.clone())?.to_bytes() == p.to_bytes(), "decompressed proof differs");
    Ok(c.to_bytes().len())
}

struct Layer {
    data: CircuitData<F, C, D>,
    proof: Proof,
    entry: Value,
}

/// Circuit with `cfg` that verifies `inner` in-circuit and re-exposes its public inputs.
fn recursive(
    vd: &VerifierOnlyCircuitData<C, D>,
    common: &CommonCircuitData<F, D>,
    inner: &Proof,
    cfg: &CircuitConfig,
    runs: usize,
) -> anyhow::Result<Layer> {
    let t = Instant::now();
    let mut b = CircuitBuilder::<F, D>::new(cfg.clone());
    let pt = b.add_virtual_proof_with_pis(common);
    let vt = b.constant_verifier_data::<C>(vd);
    b.verify_proof::<C>(&pt, &vt, common);
    b.register_public_inputs(&pt.public_inputs);
    let gates = b.num_gates();
    let data = b.build::<C>();
    let build_ms = ms(t);
    let (mut prove_ms, mut verify_ms) = (vec![], vec![]);
    let mut proof = None;
    for _ in 0..runs {
        let mut pw = PartialWitness::new();
        pw.set_proof_with_pis_target(&pt, inner)?;
        let t = Instant::now();
        let p = data.prove(pw)?;
        prove_ms.push(ms(t));
        let t = Instant::now();
        data.verify(p.clone())?;
        verify_ms.push(ms(t));
        proof = Some(p);
    }
    let proof = proof.ok_or_else(|| anyhow::anyhow!("--prove-runs must be >= 1"))?;
    anyhow::ensure!(proof.public_inputs == inner.public_inputs, "public inputs differ from inner proof");
    let f = &cfg.fri_config;
    let entry = json!({
        "gates_before_padding": gates,
        "degree_bits": data.common.degree_bits(),
        "build_ms": build_ms,
        "prove_ms": prove_ms,
        "verify_ms": verify_ms,
        "proof_bytes": proof.to_bytes().len(),
        "compressed_proof_bytes": compressed_len(&data, &proof)?,
        "rate_bits": f.rate_bits,
        "num_query_rounds": f.num_query_rounds,
        "proof_of_work_bits": f.proof_of_work_bits,
        "zero_knowledge": cfg.zero_knowledge,
    });
    Ok(Layer { data, proof, entry })
}

/// Run `f`, turning both errors and panics (the builder asserts on bad configs) into an error entry.
fn guarded(f: impl FnOnce() -> anyhow::Result<Layer>) -> (Option<Layer>, Value) {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(Ok(l)) => {
            let e = l.entry.clone();
            (Some(l), e)
        }
        Ok(Err(e)) => (None, json!({ "error": format!("{e:#}") })),
        Err(p) => {
            let m = p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()));
            (None, json!({ "error": format!("panic: {}", m.unwrap_or_default()) }))
        }
    }
}

fn summary(name: &str, e: &Value) {
    match e.get("error") {
        Some(err) => println!("{name}: ERROR {err}"),
        None => println!(
            "{name}: degree_bits {} proof {} B compressed {} B prove_ms {} verify_ms {}",
            e["degree_bits"], e["proof_bytes"], e["compressed_proof_bytes"], e["prove_ms"], e["verify_ms"]
        ),
    }
}

fn main() -> anyhow::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let arg = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned();
    let out = arg("--out").unwrap_or_else(|| "results.json".into());
    let runs: usize = arg("--prove-runs").map_or(3, |s| s.parse().unwrap());

    // Step 0: base proof.
    let fam = HashFamily::build(DEPTH);
    let sc = honest::<PoseidonTree>(DEPTH, 7);
    let (st, root, paths) = (sc.statement(), sc.root(), sc.paths());
    let bytes = fam.prove(&st, &root, &sc.w, &paths).map_err(|e| anyhow::anyhow!("base prove: {e:?}"))?;
    let base_data = fam.circuit_data();
    let base: Proof = ProofWithPublicInputs::from_bytes(bytes.clone(), &base_data.common)?;
    base_data.verify(base.clone())?;
    let base_entry = json!({
        "degree_bits": base_data.common.degree_bits(),
        "proof_bytes": bytes.len(),
        "compressed_proof_bytes": compressed_len(base_data, &base)?,
        "zero_knowledge": base_data.common.config.zero_knowledge,
    });
    summary("base", &base_entry);
    let mut res = serde_json::Map::new();
    res.insert("base".into(), base_entry);

    let (bvd, bcommon) = (&base_data.verifier_only, &base_data.common);
    match arg("--mode").as_deref().unwrap_or("basic") {
        "basic" => {}
        "wide" => return wide(&out, res, bvd, bcommon, &base, runs),
        m => anyhow::bail!("unknown --mode {m} (basic or wide)"),
    }
    let std_cfg = CircuitConfig::standard_recursion_config();
    let sweep_cfgs = [
        sweep("r3", 3, 28),
        sweep("r4", 4, 21),
        sweep("r5", 5, 17),
        sweep("r6", 6, 14),
        sweep("r7", 7, 12),
        sweep("r8", 8, 11),
    ];

    for (name, cfg) in &sweep_cfgs {
        let key = format!("one_layer_{name}");
        let (_, e) = guarded(|| recursive(bvd, bcommon, &base, cfg, runs));
        summary(&key, &e);
        res.insert(key, e);
    }

    let (mid, e) = guarded(|| recursive(bvd, bcommon, &base, &std_cfg, runs));
    summary("middle", &e);
    res.insert("middle".into(), e);
    for (name, cfg) in &sweep_cfgs {
        let key = format!("two_layer_{name}");
        let e = match &mid {
            Some(m) => guarded(|| recursive(&m.data.verifier_only, &m.data.common, &m.proof, cfg, runs)).1,
            None => json!({ "error": "middle circuit failed" }),
        };
        summary(&key, &e);
        res.insert(key, e);
    }
    // Public inputs of every outer proof were asserted equal to its inner proof's, hence to the base's
    // (the middle layer's equal the base's by the same check).

    let doc = json!({
        "plonky2_version": "1.1.0",
        "threads": rayon::current_num_threads(),
        "depth": DEPTH,
        "results": res,
    });
    std::fs::write(&out, serde_json::to_string_pretty(&doc)?)?;
    Ok(())
}

/// Rewrite the whole results file atomically (temp file in the same directory, then rename).
fn write_doc(out: &str, res: &serde_json::Map<String, Value>, mode: &str) -> anyhow::Result<()> {
    let doc = json!({
        "plonky2_version": "1.1.0",
        "threads": rayon::current_num_threads(),
        "depth": DEPTH,
        "mode": mode,
        "results": res,
    });
    let tmp = format!("{out}.tmp");
    std::fs::write(&tmp, serde_json::to_string_pretty(&doc)?)?;
    std::fs::rename(&tmp, out)?;
    Ok(())
}

/// Query-count rule: (name, security_bits, bits counted per unit of rate_bits as a fraction 1 or 1/2).
#[derive(Clone, Copy, PartialEq)]
enum Rule {
    T100,
    T128,
    P100,
}

impl Rule {
    fn name(self) -> &'static str {
        match self {
            Rule::T100 => "t100",
            Rule::T128 => "t128",
            Rule::P100 => "p100",
        }
    }
    fn security_bits(self) -> usize {
        if self == Rule::T128 { 128 } else { 100 }
    }
    /// t*: ceil((sec - pow) / rate); p100: ceil((100 - pow) / (rate / 2)).
    fn queries(self, rate_bits: usize, pow_bits: u32) -> usize {
        let need = self.security_bits() - pow_bits as usize;
        if self == Rule::P100 { (2 * need).div_ceil(rate_bits) } else { need.div_ceil(rate_bits) }
    }
}

fn wide_cfg(rule: Rule, rate_bits: usize, pow_bits: u32, cap_height: usize, strat: &FriReductionStrategy) -> CircuitConfig {
    let mut c = CircuitConfig::standard_recursion_config();
    c.security_bits = rule.security_bits();
    let f = &mut c.fri_config;
    f.rate_bits = rate_bits;
    f.proof_of_work_bits = pow_bits;
    f.cap_height = cap_height;
    f.reduction_strategy = strat.clone();
    f.num_query_rounds = rule.queries(rate_bits, pow_bits);
    c
}

type Combo = (u32, usize, FriReductionStrategy);

/// One wide-mode entry: build, prove, record, then drop the circuit; rewrite the file and print.
#[allow(clippy::too_many_arguments)]
fn wide_entry(
    out: &str,
    res: &mut serde_json::Map<String, Value>,
    inner: (&VerifierOnlyCircuitData<C, D>, &CommonCircuitData<F, D>, &Proof),
    base_pis: &[F],
    key: String,
    cfg: &CircuitConfig,
    runs: usize,
    extra: Value,
) -> anyhow::Result<()> {
    let mut e = {
        let (_layer, e) = guarded(|| {
            let l = recursive(inner.0, inner.1, inner.2, cfg, runs)?;
            anyhow::ensure!(l.proof.public_inputs == base_pis, "public inputs differ from base proof");
            Ok(l)
        });
        e
    };
    if let (Some(o), Some(x)) = (e.as_object_mut(), extra.as_object()) {
        o.extend(x.clone());
    }
    summary(&key, &e);
    std::io::stdout().flush()?;
    res.insert(key, e);
    write_doc(out, res, "wide")
}

fn wide(
    out: &str,
    mut res: serde_json::Map<String, Value>,
    bvd: &VerifierOnlyCircuitData<C, D>,
    bcommon: &CommonCircuitData<F, D>,
    base: &Proof,
    runs: usize,
) -> anyhow::Result<()> {
    use FriReductionStrategy::*;
    let strat_str = |s: &FriReductionStrategy| format!("{s:?}");
    let slug = |s: &str| s.chars().filter(|c| c.is_alphanumeric() || *c == ',').collect::<String>().replace(',', "_");

    // Setup: the two middle proofs (kept alive for the whole run).
    let mut middles: Vec<(&str, Layer)> = vec![];
    for (name, cfg) in [("middle_r3", sweep("r3", 3, 28).1), ("middle_r6", sweep("r6", 6, 14).1)] {
        let (l, mut e) = guarded(|| recursive(bvd, bcommon, base, &cfg, runs));
        if let Some(o) = e.as_object_mut() {
            o.insert("stage".into(), json!("setup"));
        }
        summary(name, &e);
        std::io::stdout().flush()?;
        res.insert(name.into(), e);
        write_doc(out, &res, "wide")?;
        if let Some(l) = l {
            middles.push((name, l));
        }
    }
    let meta = |stage: u32, rule: Rule, mid: &str, rate: usize, c: &Combo| {
        json!({ "stage": stage, "rule": rule.name(), "security_bits": rule.security_bits(), "middle": mid, "pow_bits": c.0, "cap_height": c.1,
                "strategy": strat_str(&c.2), "wide_rate_bits": rate })
    };

    // Stage 1: grid on middle_r3 at rate_bits 8, one proof each.
    let strategies = [
        ConstantArityBits(4, 5), ConstantArityBits(3, 5), ConstantArityBits(2, 5),
        ConstantArityBits(4, 7), ConstantArityBits(3, 7), MinSize(None), MinSize(Some(3)),
    ];
    let mut grid: Vec<Combo> = vec![];
    for pow in [16u32, 20, 24] {
        for cap in 1..=5usize {
            for s in &strategies {
                grid.push((pow, cap, s.clone()));
            }
        }
    }
    if let Some((_, m3)) = middles.iter().find(|(n, _)| *n == "middle_r3") {
        for c in &grid {
            let key = format!("s1_r8_p{}_c{}_{}", c.0, c.1, slug(&strat_str(&c.2)));
            let cfg = wide_cfg(Rule::T100, 8, c.0, c.1, &c.2);
            wide_entry(out, &mut res, (&m3.data.verifier_only, &m3.data.common, &m3.proof), &base.public_inputs,
                key, &cfg, 1, meta(1, Rule::T100, "middle_r3", 8, c))?;
        }
    } else {
        eprintln!("middle_r3 failed; stage 1 skipped");
    }

    // Stage 2: 4 smallest stage-1 combinations.
    let mut ranked: Vec<(u64, Combo)> = grid
        .iter()
        .filter_map(|c| {
            let key = format!("s1_r8_p{}_c{}_{}", c.0, c.1, slug(&strat_str(&c.2)));
            Some((res.get(&key)?.get("compressed_proof_bytes")?.as_u64()?, c.clone()))
        })
        .collect();
    ranked.sort_by_key(|x| x.0);
    let top: Vec<Combo> = ranked.into_iter().take(4).map(|x| x.1).collect();
    // Passes: all of t100 first (rates ascending, so <= 10 before 11 before 12), then t128 and p100
    // at rate <= 10, then t128 and p100 at rate 11, then at rate 12.
    let mut schedule: Vec<(Rule, usize)> = [7usize, 8, 9, 10, 11, 12].iter().map(|&r| (Rule::T100, r)).collect();
    for r in [7usize, 8, 9, 10, 11, 12] {
        schedule.push((Rule::T128, r));
        schedule.push((Rule::P100, r));
    }
    // Stable sort: t128/p100 entries ordered by rate band, keeping t100 first.
    schedule[6..].sort_by_key(|&(_, r)| r.max(10));
    for (rule, rate) in schedule {
        for c in &top {
            for (mname, m) in &middles {
                if rate == 8 && *mname == "middle_r3" && rule == Rule::T100 {
                    continue; // already in stage 1 (one proof); the brief asks for rate 8 only with middle_r6
                }
                let key = format!("s2_{}_{mname}_r{rate}_p{}_c{}_{}", rule.name(), c.0, c.1, slug(&strat_str(&c.2)));
                let cfg = wide_cfg(rule, rate, c.0, c.1, &c.2);
                wide_entry(out, &mut res, (&m.data.verifier_only, &m.data.common, &m.proof), &base.public_inputs,
                    key, &cfg, runs, meta(2, rule, mname, rate, c))?;
            }
        }
    }

    let mut all: Vec<(u64, &String)> = res
        .iter()
        .filter_map(|(k, v)| Some((v.get("compressed_proof_bytes")?.as_u64()?, k)))
        .filter(|(_, k)| *k != "base")
        .collect();
    all.sort();
    println!("10 smallest by compressed_proof_bytes:");
    for (b, k) in all.iter().take(10) {
        println!("{b:>8}  {k}");
    }
    Ok(())
}
