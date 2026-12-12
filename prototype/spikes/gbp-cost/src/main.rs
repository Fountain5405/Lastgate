//! Throwaway measurement: prove/verify cost of a squaring-chain R1CS circuit (dalek Bulletproofs,
//! Ristretto) as a proxy for FCMP++'s Generalized Bulletproofs circuit.
use std::time::Instant;

use bulletproofs::r1cs::{ConstraintSystem, Prover, R1CSProof, Verifier};
use bulletproofs::{BulletproofGens, PedersenGens};
use curve25519_dalek_ng::scalar::Scalar;
use merlin::Transcript;
use serde_json::{json, Map, Value};

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

/// Squaring chain with `n` gates; `witness` is Some(start) for the prover. Fixes aL[0] to `c`.
fn circuit<CS: ConstraintSystem>(cs: &mut CS, n: usize, c: Scalar, witness: Option<Scalar>) {
    let mut x = witness;
    let mut prev_out = None;
    for _ in 0..n {
        let (l, r, o) = cs.allocate_multiplier(x.map(|v| (v, v))).unwrap();
        cs.constrain(r - l);
        match prev_out {
            None => cs.constrain(l - c),
            Some(p) => cs.constrain(l - p),
        }
        prev_out = Some(o);
        x = x.map(|v| v * v);
    }
}

fn prove(pc: &PedersenGens, bp: &BulletproofGens, n: usize, c: Scalar) -> R1CSProof {
    let mut t = Transcript::new(b"gbp-cost");
    let mut p = Prover::new(pc, &mut t);
    circuit(&mut p, n, c, Some(c));
    p.prove(bp).unwrap()
}

fn verify(pc: &PedersenGens, bp: &BulletproofGens, n: usize, c: Scalar, proof: &R1CSProof) -> bool {
    let mut t = Transcript::new(b"gbp-cost");
    let mut v = Verifier::new(&mut t);
    circuit(&mut v, n, c, None);
    v.verify(proof, pc, bp).is_ok()
}

fn write_doc(out: &str, res: &Map<String, Value>) -> std::io::Result<()> {
    let doc = json!({
        "curve": "ristretto",
        "crate_versions": {"bulletproofs": "4.0.0", "curve25519-dalek-ng": "4.1.1", "merlin": "3.0.0"},
        "threads": std::thread::available_parallelism().map_or(1, |n| n.get()),
        "results": res,
    });
    let tmp = format!("{out}.tmp");
    std::fs::write(&tmp, serde_json::to_string_pretty(&doc).unwrap())?;
    std::fs::rename(&tmp, out)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arg = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned();
    let out = arg("--out").unwrap_or_else(|| "results.json".into());
    let sizes: Vec<u32> = arg("--sizes")
        .unwrap_or_else(|| "8,9,12,15,16,17,18,19,20".into())
        .split(',')
        .map(|s| s.parse().expect("bad --sizes"))
        .collect();
    let reps: usize = arg("--reps").map_or(3, |s| s.parse().unwrap());
    let reps_large: usize = arg("--reps-large").map_or(1, |s| s.parse().unwrap());
    let c = Scalar::from(3u64);
    let pc = PedersenGens::default();

    // Negative check at the smallest size: verifier uses a different public constant.
    let k0 = *sizes.iter().min().expect("no sizes");
    let n0 = 1usize << k0;
    let bp0 = BulletproofGens::new(n0, 1);
    let proof0 = prove(&pc, &bp0, n0, c);
    assert!(verify(&pc, &bp0, n0, c, &proof0), "positive check failed at k={k0}");
    println!("positive check k={k0}: verify OK");
    if verify(&pc, &bp0, n0, Scalar::from(4u64), &proof0) {
        eprintln!("ERROR: negative check passed (verification accepted a wrong public constant)");
        std::process::exit(1);
    }
    println!("negative check k={k0}: wrong constant rejected OK");

    let mut res = Map::new();
    for &k in &sizes {
        let n = 1usize << k;
        let r = if k <= 16 { reps } else { reps_large };
        let t = Instant::now();
        let bp = BulletproofGens::new(n, 1);
        let setup_ms = ms(t);
        let (mut prove_ms, mut verify_ms, mut bytes) = (vec![], vec![], 0);
        for _ in 0..r {
            let t = Instant::now();
            let proof = prove(&pc, &bp, n, c);
            prove_ms.push(ms(t));
            let t = Instant::now();
            let ok = verify(&pc, &bp, n, c, &proof);
            verify_ms.push(ms(t));
            assert!(ok, "verification failed at k={k}");
            bytes = proof.to_bytes().len();
        }
        println!("k{k}: gates {n} setup {setup_ms:.1} ms prove {prove_ms:?} verify {verify_ms:?} proof {bytes} B (prove OK, verify OK)");
        res.insert(
            format!("k{k}"),
            json!({"gates": n, "linear_constraints": 2 * n, "setup_ms": setup_ms,
                   "prove_ms": prove_ms, "verify_ms": verify_ms, "proof_bytes": bytes}),
        );
        write_doc(&out, &res).unwrap();
    }
}
