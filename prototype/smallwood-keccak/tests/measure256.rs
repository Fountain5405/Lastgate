use serde_json::Value;
use std::process::Command;

fn run(args: &[&str]) -> (Value, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_measure")).args(args).output().expect("run measure");
    assert!(out.status.success(), "measure failed: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).expect("utf-8");
    (serde_json::from_str(&text).expect("stdout is JSON"), text)
}

#[test]
fn tx_info_mode() {
    let (_, text) = run(&["tx-info"]);
    for want in ["72067", "72773", "80506", "66373", "128.09", "28185", "93458"] {
        assert!(text.contains(want), "{want} missing from tx-info output");
    }
}

#[test]
fn plain_size_mode() {
    let (v, text) = run(&["plain-size", "--variant", "z-free", "--n", "1", "--log-n", "9", "--proofs", "1"]);
    println!("{text}");
    assert_eq!(v["formula_mismatch"], 0);
    assert_eq!(v["warm_up"], 1);
    assert!(v["x_gf128"].is_number());
    assert_eq!(v["proofs"][0]["verified"], true);
}

#[test]
fn tx_size_mode() {
    let (v, text) = run(&["tx-size", "--log-n", "9", "--proofs", "1", "--seed", "1"]);
    println!("{text}");
    assert_eq!(v["formula_mismatch"], 0);
    assert_eq!(v["warm_up"], 1);
    assert_eq!(v["proofs"][0]["verified"], true);
}
