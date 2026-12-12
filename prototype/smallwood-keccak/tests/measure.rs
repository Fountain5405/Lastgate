use serde_json::Value;
use std::process::Command;

fn run(args: &[&str]) -> (Value, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_measure")).args(args).output().expect("run measure");
    assert!(out.status.success(), "measure failed: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).expect("utf-8");
    (serde_json::from_str(&text).expect("stdout is JSON"), text)
}

#[test]
fn size_mode() {
    let (v, text) = run(&["size", "--variant", "z-free", "--n", "1", "--log-n", "9", "--proofs", "1", "--seed", "1"]);
    println!("{text}");
    assert_eq!(v["formula_mismatch"], 0);
    let proofs = v["proofs"].as_array().unwrap();
    assert_eq!(proofs.len(), 1);
    assert_eq!(proofs[0]["verified"], true);
}

#[test]
fn info_mode() {
    let (_, text) = run(&["info"]);
    println!("{}", &text[..text.len().min(1500)]);
    for want in ["19316", "63762", "71952", "123.42"] {
        assert!(text.contains(want), "{want} missing from info output");
    }
}

fn round3(x: f64) -> f64 {
    (x * 1000.0).round() / 1000.0
}

#[test]
fn ratios_null_off_2048() {
    for args in [["size", "--variant", "z-free", "--n", "1", "--log-n", "10"], ["size", "--variant", "z-committed", "--n", "1", "--log-n", "9"]] {
        let mut a = args.to_vec();
        a.extend(["--proofs", "1"]);
        let (v, _) = run(&a);
        for key in ["table1_kb", "ratio", "ratio_1024"] {
            assert!(v[key].is_null(), "{args:?} {key}");
        }
    }
    let (v, _) = run(&["size", "--variant", "z-free", "--n", "1", "--log-n", "11", "--proofs", "1"]);
    assert_eq!(v["ratio"].as_f64().unwrap(), round3(v["expected_bytes"].as_f64().unwrap() / 18100.0));
}

#[test]
fn warm_up_not_recorded() {
    use smallwood_keccak::params::{PHIS, ParamSet, Variant};
    let (v, _) = run(&["size", "--variant", "z-free", "--n", "1", "--log-n", "9", "--proofs", "1", "--seed", "1"]);
    assert_eq!(v["warm_up"], 1);
    assert_eq!(v["proofs"].as_array().unwrap().len(), 1);
    let (v, _) = run(&["sweep", "--variant", "z-free", "--n", "1", "--log-n", "9"]);
    assert_eq!(v["warm_up"], 1);
    let b = ParamSet::best(Variant::ZFree, 1, v["table1_phi"].as_u64().unwrap() as usize, 512).unwrap();
    let phis = PHIS.iter().filter(|&&p| ParamSet::best(Variant::ZFree, 1, p, 512).is_ok()).count();
    let ss = ((b.s.saturating_sub(20)).max(1)..=b.s + 20).step_by(2).filter(|&s| ParamSet::new(Variant::ZFree, 1, 12, 512, s).is_ok()).count();
    let recs = v["records"].as_array().unwrap();
    assert_eq!(recs.len(), phis + ss);
    assert!(recs.iter().all(|r| r["verified"] == true));
}
