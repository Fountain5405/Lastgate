//! Measurement program: `search`, `time` and `tamper`. Every number written is measured or computed
//! by the run that writes it; the few constants say where they come from.
use serde_json::{Value, json};
use sidecar::prove::{Settings, Verdict, prove_tx, security, security_of_proof, verify_tx};
use sidecar::search::{MATRIX_BUDGET_LOG2, NoFit, Rule, TARGETS, Target, fit, grid};
use sidecar::prove::SecurityBits;
use sidecar::testgen::random_tx;
use sidecar::tx::{Public, Witness};
use rand::SeedableRng;
use rand::rngs::{StdRng, SysRng};
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::Instant;

const PLONKY3_VERSION: &str = "0.8.0"; // the exact version pinned in Cargo.toml
const STATEMENT_HASH_COLLISION_BITS: u32 = 124; // 8 elements x 31 bits / 2
const ZERO_KNOWLEDGE: &str = "hiding as configured by the library; not independently established";
const LIST_DECODING_NULL: &str = "list_decoding_bits null: the library reported 0 bits for list decoding; it cannot tell no bound from a bound of 0 bits";
const PANIC_PREFIX: &str = "the library panicked"; // the text `verify_tx` gives a caught panic
const MAX_EXAMPLES: usize = 20;
const TOP: usize = 10;

const USAGE: &str = "usage:\n  measure search --out <file.json>\n  measure time --in <search.json> --target <0..2> [--runs 5] --out <file.json>\n  measure tamper --in <search.json> --out <file.json>";

fn usage() -> ! {
    eprintln!("{USAGE}");
    std::process::exit(64)
}

fn opt(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned()
}

fn need(args: &[String], name: &str) -> String { opt(args, name).unwrap_or_else(|| usage()) }

fn fresh_tx() -> (Public, Witness) {
    let mut rng = StdRng::try_from_rng(&mut SysRng).expect("operating system randomness");
    random_tx(&mut rng)
}

fn ms(t: Instant) -> f64 { t.elapsed().as_secs_f64() * 1000.0 }

/// Write to a temporary name in the same directory, then rename, so a reader never sees half a file.
fn write(path: &str, v: &Value) {
    let tmp = format!("{path}.tmp");
    std::fs::write(&tmp, serde_json::to_string_pretty(v).unwrap()).unwrap_or_else(|e| panic!("writing {tmp}: {e}"));
    std::fs::rename(&tmp, path).unwrap_or_else(|e| panic!("renaming {tmp}: {e}"));
}

fn read(path: &str) -> Value {
    serde_json::from_str(&std::fs::read_to_string(path).unwrap_or_else(|e| panic!("reading {path}: {e}")))
        .unwrap_or_else(|e| panic!("parsing {path}: {e}"))
}

fn git_commit() -> Value { std::env::var("GIT_COMMIT").map(Value::from).unwrap_or(Value::Null) }

/// Fields common to every output file. The prover is single-threaded: no `parallel` feature is
/// enabled, and `tests/search.rs` checks that `Cargo.lock` has no `rayon` package.
fn header() -> serde_json::Map<String, Value> {
    let Value::Object(m) = json!({ "plonky3_version": PLONKY3_VERSION, "git_commit": git_commit(),
                                   "threads": 1, "parallel_feature": false,
                                   "list_decoding_null_means": LIST_DECODING_NULL }) else { unreachable!() };
    m
}

fn with_header(body: Value) -> Value {
    let mut m = header();
    let Value::Object(b) = body else { unreachable!() };
    m.extend(b);
    Value::Object(m)
}

/// The settings of the smallest proof recorded for target `index` in a search file.
/// Refuses (exit 3) a search file that is not complete: a partial file may hold a smaller proof than
/// the finished search would pick.
fn smallest(file: &Value, index: usize) -> Settings {
    if file["complete"] != Value::Bool(true) {
        eprintln!("the search file is not complete (\"complete\" is not true); refusing to use it");
        std::process::exit(3)
    }
    let s = &file["per_target"][index]["smallest"]["settings"];
    if s.is_null() { eprintln!("the search file has no proof for target {index}"); std::process::exit(3) }
    serde_json::from_value(s.clone()).expect("settings in the search file")
}

/// The estimator's rating of `s`, recomputed now, under the field names of the search records.
fn rating_fields(r: &SecurityBits) -> Value {
    json!({ "unique_decoding_bits": r.unique_decoding, "list_decoding_bits": r.list_decoding,
            "conjectured_bits_not_a_security_level": r.conjectured })
}

type Skipped = BTreeMap<String, (usize, Vec<Value>)>;

/// The whole search document; `complete` is false for the partial files written along the way.
fn search_doc(complete: bool, per_target: &[Value], all: &[Value], skipped: &Skipped, inconsistent: usize,
              not_reached: &[Value], not_fitted: &[Value]) -> Value {
    let skipped: serde_json::Map<String, Value> = skipped.iter()
        .map(|(k, (count, examples))| (k.clone(), json!({ "count": count, "examples": examples }))).collect();
    with_header(json!({
        "complete": complete,
        "targets": TARGETS, "matrix_budget_log2": MATRIX_BUDGET_LOG2,
        "per_target": per_target, "records": all, "skipped": skipped,
        "degree_bits_inconsistent": inconsistent,
        "not_reached": not_reached,
        "not_fitted": not_fitted,
    }))
}

fn search(out: &str) -> i32 {
    let start = Instant::now();
    let points = grid();
    let (mut done, mut proofs, mut exit, mut inconsistent) = (0usize, 0usize, 0, 0usize);
    let mut skipped = Skipped::new();
    let mut all: Vec<Value> = vec![];
    let mut per_target: Vec<Value> = vec![];
    let mut not_reached: Vec<Value> = vec![];
    let mut not_fitted: Vec<Value> = vec![];
    for (index, t) in TARGETS.iter().enumerate() {
        let (mut fitted, mut over26, mut over28) = (0usize, 0usize, 0usize);
        let mut kept: Vec<(u64, Value)> = vec![];
        let mut no_fit: BTreeMap<&str, usize> = [NoFit::TargetNotReachedWithin400Queries,
            NoFit::HidingFloorNotMetAtAnyHeight, NoFit::GrindingLimit].map(|r| (r.key(), 0)).into();
        for point in &points {
            done += 1;
            if done % 100 == 0 {
                eprintln!("{done} points, {proofs} proofs, {:.0} s", start.elapsed().as_secs_f64());
            }
            if done % 200 == 0 {
                write(out, &search_doc(false, &per_target, &all, &skipped, inconsistent, &not_reached, &not_fitted));
            }
            let s = match fit(point, *t) {
                Ok(s) => s,
                Err(why) => { *no_fit.entry(why.key()).or_default() += 1; continue }
            };
            fitted += 1;
            let mut skip = |reason: String| {
                let e = skipped.entry(reason).or_default();
                e.0 += 1;
                if e.1.len() < MAX_EXAMPLES { e.1.push(json!({ "target_index": index, "settings": s })); }
            };
            let (p, w) = fresh_tx();
            let t0 = Instant::now();
            let proof = match catch_unwind(AssertUnwindSafe(|| prove_tx(&s, &p, &w))) {
                Ok(Ok(x)) => x,
                Ok(Err(e)) => { skip(format!("prove refused: {e:?}")); continue }
                Err(_) => {
                    eprintln!("BUG: the prover panicked; target {index}; {s:?}");
                    skip("prover panicked".into());
                    exit = 2;
                    continue;
                }
            };
            let prove_ms = ms(t0);
            proofs += 1;
            let t0 = Instant::now();
            let verdict = verify_tx(&s, &p, &proof);
            let verify_ms = ms(t0);
            if let Verdict::Reject(why) = &verdict {
                eprintln!("BUG: a fresh proof failed to verify: {why}; target {index}; {s:?}");
                skip(format!("proof failed to verify: {why}"));
                exit = 2;
                continue;
            }
            // The three ratings are the estimator's rating of the settings. The only thing read
            // from the proof is its recorded table height, which must match the settings.
            let rating = security(&s);
            let consistent = security_of_proof(&s, &proof).is_some();
            if !consistent {
                eprintln!("BUG: the proof's table height does not match its settings; target {index}; {s:?}");
                inconsistent += 1;
                exit = 2;
            }
            let (elements, public_bytes) = (s.largest_matrix_elements(), p.to_values().len() * 4);
            let (in26, in28) = (elements <= 1u64 << MATRIX_BUDGET_LOG2[0], elements <= 1u64 << MATRIX_BUDGET_LOG2[1]);
            let rec = json!({
                "target_bits": t.bits,
                "rule": t.rule,
                "settings": s,
                "proof_bytes": proof.len(),
                "public_bytes": public_bytes,
                "proof_plus_public_bytes": proof.len() + public_bytes,
                "unique_decoding_bits": rating.unique_decoding,
                "list_decoding_bits": rating.list_decoding,
                "conjectured_bits_not_a_security_level": rating.conjectured,
                "degree_bits_consistent": consistent,
                "statement_hash_collision_bits": STATEMENT_HASH_COLLISION_BITS,
                "largest_matrix_elements": elements,
                "within_budget_2_26": in26,
                "within_budget_2_28": in28,
                "grinding_work_log2": s.grinding_work_log2(), // null when every site is off
                "search_prove_ms": prove_ms,
                "search_verify_ms": verify_ms,
                "verified": verdict == Verdict::Accept,
                "zero_knowledge": ZERO_KNOWLEDGE,
            });
            over26 += !in26 as usize;
            over28 += !in28 as usize;
            let rated = match t.rule {
                Rule::ListDecoding => rating.list_decoding,
                Rule::UniqueDecoding => Some(rating.unique_decoding),
            };
            if in26 && consistent && rated.is_some_and(|b| b >= t.bits as f64) {
                kept.push((proof.len() as u64, rec.clone()));
            }
            all.push(rec);
        }
        kept.sort_by_key(|k| k.0);
        let top: Vec<Value> = kept.iter().take(TOP).map(|k| k.1.clone()).collect();
        let mut nf = json!({ "target_index": index, "target": t });
        for (k, n) in &no_fit { nf[*k] = (*n).into(); }
        not_fitted.push(nf);
        if top.is_empty() { not_reached.push(json!({ "target_index": index, "target": t })); }
        print_row(index, t, top.first());
        per_target.push(json!({
            "index": index, "target_bits": t.bits, "rule": t.rule,
            "grid_points_fitted": fitted, "grid_points_total": points.len(),
            "over_budget_2_26": over26, "over_budget_2_28": over28,
            "smallest": top.first().cloned().unwrap_or(Value::Null), "top": top,
        }));
    }
    write(out, &search_doc(true, &per_target, &all, &skipped, inconsistent, &not_reached, &not_fitted));
    exit
}

fn print_row(index: usize, t: &Target, rec: Option<&Value>) {
    let head = format!("target {index}: {} bits {:?}", t.bits, t.rule);
    let head = if t.bits == 128 {
        format!("{head} (proof soundness 128; statement hashes about {STATEMENT_HASH_COLLISION_BITS})")
    } else { head };
    let Some(r) = rec else { return println!("{head}: no proof reached it") };
    let s = &r["settings"];
    println!("{head} | {} bytes | {} | blowup {} | queries {} | arity {} | final poly {} | grinding {}/{}/{}/{} | height {}",
        r["proof_bytes"], s["ext"], s["log_blowup"], s["num_queries"], s["max_log_arity"],
        s["log_final_poly_len"], s["batch_pow_bits"], s["commit_pow_bits"], s["query_pow_bits"],
        s["ood_pow_bits"], s["log_height"]);
}

fn time(input: &str, index: usize, runs: usize, out: &str) -> i32 {
    let s = smallest(&read(input), index);
    let rating = security(&s);
    let rated = match TARGETS[index].rule { Rule::ListDecoding => rating.list_decoding, Rule::UniqueDecoding => Some(rating.unique_decoding) };
    let meets = rated.is_some_and(|b| b >= TARGETS[index].bits as f64);
    if !meets { eprintln!("WARNING: the recomputed rating does not reach the target under its rule"); }
    let (mut prove, mut verify, mut bytes, mut exit) = (vec![], vec![], vec![], 0);
    for _ in 0..runs {
        let (p, w) = fresh_tx();
        let t0 = Instant::now();
        let proof = prove_tx(&s, &p, &w).expect("a setting that proved in the search must prove again");
        prove.push(ms(t0));
        let t0 = Instant::now();
        let verdict = verify_tx(&s, &p, &proof);
        verify.push(ms(t0));
        bytes.push(proof.len());
        if let Verdict::Reject(why) = verdict { eprintln!("BUG: a fresh proof failed to verify: {why}"); exit = 2; }
    }
    write(out, &with_header(json!({
        "target_index": index, "target": TARGETS[index], "settings": s, "runs": runs,
        "recomputed_rating": rating_fields(&rating), "meets_target_by_estimator": meets,
        "prove_ms": prove, "verify_ms": verify,
        "proof_bytes": bytes, "proof_bytes_min": bytes.iter().min(), "proof_bytes_max": bytes.iter().max(),
        "verified_all": exit == 0, "zero_knowledge": ZERO_KNOWLEDGE,
    })));
    exit
}

fn tamper(input: &str, out: &str) -> i32 {
    let s = smallest(&read(input), 0);
    let rating = security(&s);
    let (p, w) = fresh_tx();
    let proof = prove_tx(&s, &p, &w).expect("a setting that proved in the search must prove again");
    let honest = verify_tx(&s, &p, &proof) == Verdict::Accept;
    let old_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {})); // caught panics are counted below, not printed
    let start = Instant::now();
    let (mut rejected, mut panics, mut accepted) = (0usize, 0usize, vec![]);
    for i in 0..proof.len() {
        if i > 0 && i % 10_000 == 0 { eprintln!("tamper: offset {i}, {:.0} s", start.elapsed().as_secs_f64()); }
        for mask in [0x01u8, 0xFF] {
            let mut b = proof.clone();
            b[i] ^= mask;
            match verify_tx(&s, &p, &b) {
                Verdict::Accept => accepted.push(json!({ "offset": i, "xor": mask })),
                Verdict::Reject(why) => { rejected += 1; panics += why.starts_with(PANIC_PREFIX) as usize }
            }
        }
    }
    std::panic::set_hook(old_hook);
    write(out, &with_header(json!({
        "target_index": 0, "target": TARGETS[0],
        "recomputed_rating": rating_fields(&rating),
        "settings": s, "proof_bytes": proof.len(), "unaltered_proof_verified": honest,
        "alterations_tried": proof.len() * 2, "rejected": rejected,
        "rejected_with_caught_panic": panics, "accepted": accepted.len(), "accepted_alterations": accepted,
    })));
    if !honest { eprintln!("BUG: the unaltered proof failed to verify"); return 2 }
    i32::from(!accepted.is_empty())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let rest = &args[args.len().min(1)..];
    let wants_help = rest.iter().any(|a| a == "--help" || a == "-h");
    let code = match args.first().map(String::as_str) {
        Some("search") if wants_help => { println!("measure search --out <file.json>\n  Prove one random instance at every grid point that reaches each target; write all records."); 0 }
        Some("time") if wants_help => { println!("measure time --in <search.json> --target <0..2> [--runs 5] --out <file.json>\n  Fresh proofs of the smallest setting for the target; the build is single-threaded."); 0 }
        Some("tamper") if wants_help => { println!("measure tamper --in <search.json> --out <file.json>\n  XOR 0x01 and 0xFF into every byte of one proof; exit 1 if any alteration is accepted."); 0 }
        Some("search") => search(&need(rest, "--out")),
        Some("time") => {
            let runs = opt(rest, "--runs").map_or(5, |r| r.parse().unwrap_or_else(|_| usage()));
            let index: usize = need(rest, "--target").parse().unwrap_or_else(|_| usage());
            if index >= TARGETS.len() { usage() }
            time(&need(rest, "--in"), index, runs, &need(rest, "--out"))
        }
        Some("tamper") => tamper(&need(rest, "--in"), &need(rest, "--out")),
        Some("--help" | "-h") => { println!("{USAGE}"); 0 }
        _ => usage(),
    };
    std::process::exit(code)
}
