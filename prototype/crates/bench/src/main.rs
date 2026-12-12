//! Benchmark: sizes and times of the two proof families, written as JSON.
//!
//! What each number covers:
//! - `hash.build_s`: `HashFamily::build(depth)` alone. `curve.setup_s`: `CurveFamily::setup` alone.
//! - `prove_s[i]`: one call of that family's `Family::prove` for the same statement and witness, timed
//!   per family (`build_tx`, which does both, is not timed).
//! - `verify_ms[i]`: one call of that family's `Family::verify` on a valid proof (must return true).
//! - `proof_bytes`: length of that family's proof. `tx_bytes`: `Transaction::to_bytes().len()` of a
//!   transaction made from one proof of each family; it must pass `Ledger::apply` on a fresh ledger.
//!
//! Honesty notes (also written to the JSON as `notes`):
//! 1. hash.prove_s includes one internal verification of the proof just made; see hash.verify_ms for
//!    what one verification costs.
//! 2. curve.prove_s includes two syntheses of the constraint system: one to check satisfiability, one
//!    inside Groth16. A bare Groth16 prover does one.
use curvefam::{CurveFamily, Fr, count_constraints};
use hashfam::HashFamily;
use rand::{RngCore, SeedableRng, rngs::StdRng};
use record::{Family, InputWitness, Note, Witness, owner_tag, record, statement_of};
use serde_json::{Value, json};
use std::time::Instant;
use twoproofs::{Families, Ledger, Transaction};

const NOTES: [&str; 2] = [
    "hash.prove_s includes one internal verification of the proof just made; see hash.verify_ms for what one verification costs.",
    "curve.prove_s includes two syntheses of the constraint system: one to check satisfiability, one inside Groth16. A bare Groth16 prover does one.",
];
const AMOUNTS: [u64; 5] = [5, 70, 6, 30, 7];
const FEE: u64 = 1;

fn die(msg: &str) -> ! {
    eprintln!("bench: {msg}");
    std::process::exit(1);
}

fn bytes(rng: &mut StdRng) -> [u8; 32] {
    let mut b = [0u8; 32];
    rng.fill_bytes(&mut b);
    b
}

fn median(v: &[f64]) -> f64 {
    let mut s = v.to_vec();
    s.sort_by(|a, b| a.total_cmp(b));
    let n = s.len();
    if n % 2 == 1 { s[n / 2] } else { (s[n / 2 - 1] + s[n / 2]) / 2.0 }
}

fn status_kb(key: &str) -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines().find_map(|l| l.strip_prefix(key)?.trim_start_matches(':').trim().trim_end_matches("kB").trim().parse().ok())
        })
        .unwrap_or(0)
}

fn cpu() -> String {
    std::fs::read_to_string("/proc/cpuinfo")
        .ok()
        .and_then(|s| s.lines().find_map(|l| l.strip_prefix("model name")?.split_once(':').map(|x| x.1.trim().to_string())))
        .unwrap_or_else(|| "unknown".into())
}

fn main() {
    let (mut depth, mut runs, mut out) = (None, None, None);
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let v = args.next().unwrap_or_else(|| die(&format!("{a} needs a value")));
        match a.as_str() {
            "--depth" => depth = v.parse::<usize>().ok(),
            "--runs" => runs = v.parse::<usize>().ok(),
            "--out" => out = Some(v),
            _ => die(&format!("unknown argument {a}")),
        }
    }
    let (Some(depth), Some(runs), Some(out)) = (depth, runs, out) else {
        die("usage: bench --depth <n> --runs <k> --out <file.json>")
    };
    if runs == 0 {
        die("--runs must be at least 1");
    }

    // Notes as in twoproofs/tests/rule.rs, with secrets from a seeded generator.
    let mut rng = StdRng::seed_from_u64(7);
    let sks: Vec<[u8; 32]> = (0..5).map(|_| bytes(&mut rng)).collect();
    let rhos: Vec<[u8; 32]> = (0..5).map(|_| bytes(&mut rng)).collect();
    let out_sks = [bytes(&mut rng), bytes(&mut rng)];
    let out_rhos = [bytes(&mut rng), bytes(&mut rng)];
    let minted = |i: usize| Note { amount: AMOUNTS[i], owner: owner_tag(&sks[i]), rho: rhos[i] };
    let input = |i: usize| InputWitness { note: minted(i), sk: sks[i], position: i as u64 };
    let out_note = |j: usize, amount: u64| Note { amount, owner: owner_tag(&out_sks[j]), rho: out_rhos[j] };
    let fresh_ledger = || {
        let mut l = Ledger::new(depth);
        for i in 0..5 {
            l.mint(&record(&minted(i)));
        }
        l
    };
    let w = Witness { inputs: [input(1), input(3)], outputs: [out_note(0, 60), out_note(1, 39)] };

    let t = Instant::now();
    let hash = HashFamily::build(depth);
    let hash_build_s = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let (curve, _trapdoor) = CurveFamily::setup(depth, &mut StdRng::seed_from_u64(5));
    let curve_setup_s = t.elapsed().as_secs_f64();
    let fam = Families { curve, hash };

    let ledger = fresh_ledger();
    let (root_curve, root_hash) = ledger.roots();
    let (rc, rh) = Transaction {
        st: statement_of(&w, FEE),
        root_curve,
        root_hash,
        curve_proof: vec![],
        hash_proof: vec![],
    }
    .roots()
    .unwrap_or_else(|| die("ledger roots not canonical"));
    let st = statement_of(&w, FEE);
    let paths = std::array::from_fn::<_, 2, _>(|i| ledger.paths(w.inputs[i].position));
    let curve_paths: [Vec<Fr>; 2] = std::array::from_fn(|i| paths[i].0.clone());
    let hash_paths: [Vec<[u64; 4]>; 2] = std::array::from_fn(|i| paths[i].1.clone());

    let (mut hp_s, mut hv_ms, mut cp_s, mut cv_ms) = (vec![], vec![], vec![], vec![]);
    let (mut hash_proof, mut curve_proof) = (vec![], vec![]);
    for _ in 0..runs {
        let t = Instant::now();
        let p = fam.hash.prove(&st, &rh, &w, &hash_paths).unwrap_or_else(|e| die(&format!("hash prove: {e:?}")));
        hp_s.push(t.elapsed().as_secs_f64());
        hash_proof = p;
        let t = Instant::now();
        let ok = fam.hash.verify(&st, &rh, &hash_proof);
        hv_ms.push(t.elapsed().as_secs_f64() * 1e3);
        if !ok {
            die("hash proof did not verify");
        }

        let t = Instant::now();
        let p = fam.curve.prove(&st, &rc, &w, &curve_paths).unwrap_or_else(|e| die(&format!("curve prove: {e:?}")));
        cp_s.push(t.elapsed().as_secs_f64());
        curve_proof = p;
        let t = Instant::now();
        let ok = fam.curve.verify(&st, &rc, &curve_proof);
        cv_ms.push(t.elapsed().as_secs_f64() * 1e3);
        if !ok {
            die("curve proof did not verify");
        }
    }

    // The transaction must be accepted before any timing is reported.
    let tx = Transaction { st, root_curve, root_hash, curve_proof, hash_proof };
    if let Err(e) = fresh_ledger().apply(&fam, &tx) {
        die(&format!("ledger rejected the transaction: {e:?}"));
    }
    let tx_bytes = tx.to_bytes().len();

    let bd = count_constraints(depth);
    let peak = status_kb("VmHWM");
    let report = json!({
        "commit": std::env::var("GIT_COMMIT").ok().filter(|c| !c.is_empty()).unwrap_or_else(|| "unknown".into()),
        "depth": depth, "runs": runs, "threads": rayon::current_num_threads(), "cpu": cpu(),
        "notes": NOTES,
        "hash": { "id": HashFamily::ID, "build_s": hash_build_s, "degree_bits": fam.hash.degree_bits(),
                  "prove_s": hp_s, "verify_ms": hv_ms, "proof_bytes": tx.hash_proof.len() },
        "curve": { "id": CurveFamily::ID, "setup_s": curve_setup_s, "constraints": fam.curve.num_constraints(),
                   "breakdown": { "sha256_per_block": bd.sha256_per_block, "blake2s_per_block": bd.blake2s_per_block,
                                  "pedersen_per_level": bd.pedersen_per_level },
                   "prove_s": cp_s, "verify_ms": cv_ms, "proof_bytes": tx.curve_proof.len() },
        "tx_bytes": tx_bytes, "peak_rss_kb": peak,
        "peak_rss_note": "whole process, both families resident",
    });
    let text = serde_json::to_string_pretty(&report).unwrap_or_else(|e| die(&e.to_string()));
    std::fs::write(&out, text + "\n").unwrap_or_else(|e| die(&format!("write {out}: {e}")));

    let f = |v: &Value| v.as_u64().unwrap_or(0);
    println!("depth {depth}, {runs} runs, {} threads", rayon::current_num_threads());
    println!("hash : prove median {:.3} s, verify median {:.3} ms, proof {} bytes, degree bits {}",
        median(&hp_s), median(&hv_ms), f(&report["hash"]["proof_bytes"]), fam.hash.degree_bits());
    println!("curve: prove median {:.3} s, verify median {:.3} ms, proof {} bytes, {} constraints",
        median(&cp_s), median(&cv_ms), f(&report["curve"]["proof_bytes"]), fam.curve.num_constraints());
    println!("transaction {tx_bytes} bytes, peak memory {peak} kB");
}
