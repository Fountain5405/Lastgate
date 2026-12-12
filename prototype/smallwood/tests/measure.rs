use serde_json::Value;
use std::process::Command;

fn run(args: &[&str]) -> Value {
    let out = Command::new(env!("CARGO_BIN_EXE_measure")).args(args).output().expect("run measure");
    assert!(out.status.success(), "measure failed: {}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).expect("stdout is JSON")
}

#[test]
fn size_mode_two_proofs() {
    let v = run(&["size", "--lambda", "100", "--log-n", "10", "--proofs", "2"]);
    assert_eq!(v["formula_mismatch"], 0);
    assert!(v["encoding_build_ms"].as_f64().unwrap() > 0.0);
    let proofs = v["proofs"].as_array().unwrap();
    assert_eq!(proofs.len(), 2);
    for p in proofs {
        assert_eq!(p["verified"], true);
        assert_eq!(p["bytes"], p["proof_len"]);
        assert!(p["prove_ms"].as_f64().unwrap() > 0.0);
    }
}

#[test]
fn info_mode_has_predicted_rows() {
    let v = run(&["info"]);
    let rows = v["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 8);
    let worst = [67420u64, 45960, 38192, 33740, 50602, 35373, 29390, 26366];
    let expected = [66387u64, 45320, 37736, 33387, 49944, 34979, 29116, 26163];
    for (i, r) in rows.iter().enumerate() {
        assert_eq!(r["worst_bytes"].as_u64().unwrap(), worst[i], "row {i}");
        assert_eq!(r["expected_bytes"].as_f64().unwrap().round() as u64, expected[i], "row {i}");
    }
    assert_eq!(v["constants"]["omega"], 14750);
    assert_eq!(v["constants"]["direct_constraints"], 52);
    // derived from the encoding at run time (spec 2.9)
    assert_eq!(v["constants"]["sbox_rows"], 13320);
    assert_eq!(v["constants"]["bit_rows"], 326);
    assert_eq!(v["constants"]["selection_rows"], 512);
    assert_eq!(v["constants"]["permutations"], 90);
}

fn bytes_and_a_mt(v: &Value) -> Vec<(u64, u64)> {
    v["proofs"].as_array().unwrap().iter().map(|p| (p["bytes"].as_u64().unwrap(), p["a_mt"].as_u64().unwrap())).collect()
}

#[test]
fn sweep_mode() {
    let v = run(&["sweep", "--lambda", "100", "--log-n", "10"]);
    let recs = v["records"].as_array().unwrap();
    assert!(!recs.is_empty());
    assert!(v["encoding_build_ms"].as_f64().unwrap() > 0.0);
    let mut last = 0;
    for r in recs {
        let s = r["s"].as_u64().unwrap();
        assert!(s > last);
        last = s;
        assert_eq!(r["verified"], true);
        assert_eq!(r["bytes"], r["proof_len"]);
    }
}

#[test]
fn seed_determinism() {
    let a = ["size", "--lambda", "100", "--log-n", "10", "--proofs", "2"];
    let run_seed = |seed: &str| bytes_and_a_mt(&run(&[&a[..], &["--seed", seed]].concat()));
    assert_eq!(run_seed("5"), run_seed("5"));
    assert_ne!(run_seed("5"), run_seed("6"));
}

#[test]
fn usage_error() {
    let out = Command::new(env!("CARGO_BIN_EXE_measure")).arg("bogus").output().unwrap();
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
}
