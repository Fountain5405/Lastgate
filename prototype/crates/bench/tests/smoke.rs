use std::process::Command;

#[test]
#[ignore = "heavy: run in the lab"]
fn depth_4_single_run() {
    let out = std::env::temp_dir().join(format!("bench-smoke-{}.json", std::process::id()));
    let st = Command::new(env!("CARGO_BIN_EXE_bench"))
        .args(["--depth", "4", "--runs", "1", "--out"])
        .arg(&out)
        .status()
        .expect("run bench");
    assert!(st.success());
    let v: serde_json::Value = serde_json::from_slice(&std::fs::read(&out).unwrap()).unwrap();
    std::fs::remove_file(&out).unwrap();
    let n = |p: &str| v.pointer(p).and_then(|x| x.as_u64()).unwrap_or_else(|| panic!("missing {p}"));
    let (hp, cp) = (n("/hash/proof_bytes"), n("/curve/proof_bytes"));
    assert!(hp > 0);
    assert_eq!(cp, 192);
    assert!(n("/tx_bytes") > hp + cp);
    assert!(n("/curve/constraints") > 0);
    for p in ["/hash/prove_s", "/hash/verify_ms", "/curve/prove_s", "/curve/verify_ms"] {
        assert_eq!(v.pointer(p).and_then(|x| x.as_array()).map(|a| a.len()), Some(1), "{p}");
    }
}
