//! Measurement program: `size`, `sweep` and `info`. JSON on standard output only.
use rand::SeedableRng;
use rand::rngs::StdRng;
use serde_json::{Value, json};
use sidecar::testgen::random_tx;
use smallwood::encoding::encoding;
use smallwood::{ELL, Lambda, M_LCS, OMEGA, Params, TAU_PRIME, inspect, prove, verify};
use std::time::Instant;

const USAGE: &str = "usage:\n  measure size --lambda <128|100> --log-n <10..16> [--s <s>] --proofs <k> [--seed <u64>]\n  measure sweep --lambda <128|100> --log-n <10..16> [--seed <u64>]\n  measure info";

fn fail(msg: &str) -> ! {
    eprintln!("{msg}\n{USAGE}");
    std::process::exit(2)
}

fn opt(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned()
}

fn num<T: std::str::FromStr>(args: &[String], name: &str, default: Option<T>) -> T {
    match opt(args, name) {
        Some(v) => v.parse().unwrap_or_else(|_| fail(&format!("bad value for {name}"))),
        None => default.unwrap_or_else(|| fail(&format!("missing {name}"))),
    }
}

fn lambda_of(args: &[String]) -> Lambda {
    match num::<u32>(args, "--lambda", None) {
        128 => Lambda::L128,
        100 => Lambda::L100,
        _ => fail("--lambda must be 128 or 100"),
    }
}

fn log_n_of(args: &[String]) -> usize {
    let l: u32 = num(args, "--log-n", None);
    if !(10..=16).contains(&l) {
        fail("--log-n must be in 10..=16");
    }
    1 << l
}

fn ms(d: std::time::Duration) -> f64 {
    (d.as_secs_f64() * 1e6).round() / 1e3 // microsecond resolution
}

fn param_fields(p: &Params) -> Value {
    json!({
        "lambda": p.lambda.bits(), "eta": p.lambda.eta(), "N": p.n_leaves(), "s": p.s,
        "s_prime": p.s_prime, "eta_decs": p.eta_decs, "n": p.n, "fixed_len": p.fixed_len(),
    })
}

/// Builds the one-time encoding tables before any timed call; returns the time it took.
fn build_encoding() -> f64 {
    let t = Instant::now();
    std::hint::black_box(encoding());
    ms(t.elapsed())
}

/// One fresh proof; returns the record and whether it verified with matching length.
fn one(p: &Params, rng: &mut StdRng) -> (Value, bool, bool) {
    let (public, w) = random_tx(rng);
    let t = Instant::now();
    let proof = prove(p, &public, &w, rng).unwrap_or_else(|e| fail(&format!("prove failed: {e:?}")));
    let prove_ms = ms(t.elapsed());
    let t = Instant::now();
    let ok = verify(p, &public, &proof).is_ok();
    let verify_ms = ms(t.elapsed());
    let a_mt = inspect(p, &public, &proof).map(|i| i.a_mt);
    let plen = a_mt.map(|a| p.proof_len(a));
    let mismatch = plen != Some(proof.len());
    let mut rec = param_fields(p);
    let o = rec.as_object_mut().unwrap();
    o.insert("bytes".into(), proof.len().into());
    o.insert("a_mt".into(), json!(a_mt));
    o.insert("proof_len".into(), json!(plen));
    o.insert("prove_ms".into(), prove_ms.into());
    o.insert("verify_ms".into(), verify_ms.into());
    o.insert("verified".into(), ok.into());
    (rec, ok, mismatch)
}

fn size(args: &[String]) -> (Value, bool) {
    let (lambda, n_leaves) = (lambda_of(args), log_n_of(args));
    let k: usize = num(args, "--proofs", None);
    let seed: u64 = num(args, "--seed", Some(1));
    let p = match opt(args, "--s") {
        Some(_) => Params::new(lambda, n_leaves, num(args, "--s", None)).unwrap_or_else(|e| fail(&format!("bad --s: {e:?}"))),
        None => Params::best(lambda, n_leaves),
    };
    let encoding_build_ms = build_encoding();
    let mut rng = StdRng::seed_from_u64(seed);
    let (mut proofs, mut all_ok, mut mismatches) = (Vec::new(), true, 0);
    for _ in 0..k {
        let (rec, ok, mm) = one(&p, &mut rng);
        all_ok &= ok;
        mismatches += mm as usize;
        proofs.push(rec);
    }
    let mut out = param_fields(&p);
    let o = out.as_object_mut().unwrap();
    o.insert("mode".into(), "size".into());
    o.insert("seed".into(), seed.into());
    o.insert("encoding_build_ms".into(), encoding_build_ms.into());
    o.insert("a_mt_expected".into(), p.a_mt_expected().into());
    o.insert("a_mt_worst".into(), p.a_mt_worst().into());
    o.insert("opening_bits".into(), p.opening_bits().into());
    o.insert("decs_bits".into(), p.decs_bits().into());
    o.insert("formula_mismatch".into(), mismatches.into());
    o.insert("proofs".into(), proofs.into());
    (out, all_ok && mismatches == 0)
}

fn sweep(args: &[String]) -> (Value, bool) {
    let (lambda, n_leaves) = (lambda_of(args), log_n_of(args));
    let seed: u64 = num(args, "--seed", Some(1));
    let encoding_build_ms = build_encoding();
    let mut rng = StdRng::seed_from_u64(seed);
    let (mut recs, mut good) = (Vec::new(), true);
    for s in (16..=200).step_by(4) {
        let Ok(p) = Params::new(lambda, n_leaves, s) else { continue };
        let (rec, ok, mm) = one(&p, &mut rng);
        good &= ok && !mm;
        recs.push(rec);
    }
    (json!({"mode": "sweep", "seed": seed, "encoding_build_ms": encoding_build_ms, "records": recs}), good)
}

fn info() -> (Value, bool) {
    let mut rows = Vec::new();
    for lambda in [Lambda::L128, Lambda::L100] {
        for n_leaves in [1024, 4096, 16384, 65536] {
            let p = Params::best(lambda, n_leaves);
            let d = lambda.digest_len() as f64;
            let mut r = param_fields(&p);
            let o = r.as_object_mut().unwrap();
            o.insert("a_mt_expected".into(), p.a_mt_expected().into());
            o.insert("a_mt_worst".into(), p.a_mt_worst().into());
            o.insert("expected_bytes".into(), (p.fixed_len() as f64 + d * p.a_mt_expected()).into());
            o.insert("worst_bytes".into(), (p.fixed_len() + lambda.digest_len() * p.a_mt_worst()).into());
            o.insert("opening_bits".into(), p.opening_bits().into());
            o.insert("decs_bits".into(), p.decs_bits().into());
            rows.push(r);
        }
    }
    let enc = encoding();
    let sbox_rows = enc.a_s.iter().filter(|a| !a.terms.is_empty()).count();
    let bit_rows = enc.a_q.iter().zip(&enc.e_m).filter(|(q, m)| !q.terms.is_empty() && m.terms.is_empty()).count();
    let selection_rows = enc.a_q.iter().zip(&enc.e_m).filter(|(q, m)| !q.terms.is_empty() && !m.terms.is_empty()).count();
    assert_eq!(sbox_rows % 148, 0, "S-box rows are not a whole number of permutations");
    let constants = json!({
        "omega": OMEGA, "ell": ELL, "tau_prime": TAU_PRIME, "m_lcs": M_LCS, "permutations": sbox_rows / 148,
        "sbox_rows": sbox_rows, "bit_rows": bit_rows, "selection_rows": selection_rows,
        "direct_constraints": enc.direct.len(),
    });
    (json!({"mode": "info", "constants": constants, "rows": rows}), true)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (out, good) = match args.first().map(String::as_str) {
        Some("size") => size(&args),
        Some("sweep") => sweep(&args),
        Some("info") => info(),
        _ => fail("unknown or missing mode"),
    };
    println!("{}", serde_json::to_string_pretty(&out).expect("json"));
    if !good {
        eprintln!("a proof failed to verify or its length differs from proof_len(a_mt)");
        std::process::exit(1);
    }
}
