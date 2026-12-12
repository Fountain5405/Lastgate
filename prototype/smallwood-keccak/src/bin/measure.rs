//! Measurement program: `info`, `size`, `sweep` (D3a) and `tx-info`, `tx-size`, `plain-size` (D3b). JSON on standard output only; single-threaded;
//! the clock runs around `prove` and `verify` only.
use rand::SeedableRng;
use rand::rngs::StdRng;
use serde_json::{Value, json};
use smallwood_keccak::keccak::matrices;
use smallwood_keccak::layout::random_statement;
use smallwood_keccak::params::{ErrorBits, ETA, LX, L_P, M_LCS, N_M, N_TX, OMEGA_V, PHIS, ParamSet, ROWS_USED, TABLE1, TX_LEAVES, Variant};
use smallwood_keccak::tx_ref::random_tx;
use smallwood_keccak::{inspect, inspect_plain, inspect_tx, prove, prove_plain, prove_tx, verify, verify_plain, verify_tx};
use std::time::Instant;

const USAGE: &str = "usage:\n  measure info\n  measure size --variant <z-free|z-committed> --n <n> [--phi <phi>] --log-n <9..14> [--s <s>] --proofs <k> [--seed <u64>]\n  measure sweep --variant <z-free|z-committed> --n <n> --log-n <9..14> [--seed <u64>]\n  measure tx-info\n  measure tx-size --log-n <9..12> [--phi <phi>] [--s <s>] --proofs <k> [--seed <u64>] [--msg-len <bytes>]\n  measure plain-size --variant <z-free|z-committed> --n <n> [--phi <phi>] --log-n <9..14> [--s <s>] --proofs <k> [--seed <u64>]";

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

fn variant_of(args: &[String]) -> Variant {
    match opt(args, "--variant").as_deref() {
        Some("z-free") => Variant::ZFree,
        Some("z-committed") => Variant::ZCommitted,
        _ => fail("--variant must be z-free or z-committed"),
    }
}

fn leaves_of(args: &[String]) -> usize {
    let l: u32 = num(args, "--log-n", None);
    if !(9..=14).contains(&l) {
        fail("--log-n must be in 9..=14");
    }
    1 << l
}

fn name(v: Variant) -> &'static str {
    if v == Variant::ZFree { "z-free" } else { "z-committed" }
}

fn ms(d: std::time::Duration) -> f64 {
    (d.as_secs_f64() * 1e6).round() / 1e3 // microsecond resolution
}

fn r2(x: f64) -> f64 {
    (x * 100.0).round() / 100.0
}

fn r3(x: f64) -> f64 {
    (x * 1000.0).round() / 1000.0
}

fn bits(b: &ErrorBits) -> Value {
    let mut v = json!({
        "decs": r2(b.decs), "lcs_open": r2(b.lcs_open), "lcs_gamma": r2(b.lcs_gamma),
        "linearization": r2(b.linearization), "out_point": r2(b.out_point), "level1_round": r2(b.level1_round),
        "deg2_round": r2(b.deg2_round), "batch_alpha": r2(b.batch_alpha), "merge_gamma": r2(b.merge_gamma),
        "ringswitch_batch": r2(b.ringswitch_batch), "min": r2(b.min()),
    });
    // D3b terms (None in D3a, so D3a's output is unchanged).
    for (k, x) in [("tail_round", b.tail_round), ("l2last_plus_gamma", b.l2last_plus_gamma), ("l2last_plus_tau", b.l2last_plus_tau), ("pc_round", b.pc_round)] {
        if let Some(x) = x {
            v[k] = json!(r2(x));
        }
    }
    v
}

/// Table 1's size in kB (paper) for n permutations, if n is a Table 1 row.
fn table1(n: usize) -> Option<(usize, f64)> {
    TABLE1.iter().find(|r| r.0 == n).map(|r| (r.1, r.2))
}

fn params(ps: &ParamSet) -> Value {
    let sh = &ps.shape;
    json!({
        "variant": name(sh.variant), "n": sh.n, "phi": sh.phi, "N": ps.n_leaves, "s": ps.s, "s_prime": ps.s_prime,
        "eta_decs": ps.eta_decs, "n_rows": ps.n_rows, "tau_prime": sh.tau_prime, "l_star": sh.l_star,
        "omega_i": sh.omega_i, "fixed_len": ps.fixed_len(),
    })
}

/// Predicted-size fields: a_MT expected and worst, expected and worst bytes, the paper formula, Table 1 ratios.
fn predicted(ps: &ParamSet) -> Value {
    let e = ps.expected_len();
    // Spec 5.5 defines the Table 1 ratio only for z-free at N = 2048; null otherwise.
    let t1 = table1(ps.shape.n).filter(|_| ps.shape.variant == Variant::ZFree && ps.n_leaves == 2048);
    json!({
        "a_mt_expected": r2(ps.a_mt_expected()), "a_mt_worst": ps.a_mt_worst(),
        "expected_bytes": e.round() as u64, "worst_bytes": ps.worst_len(), "paper_formula": ps.paper_formula().round() as u64,
        "table1_kb": t1.map(|t| t.1),
        "ratio": t1.map(|t| r3(e / (t.1 * 1000.0))), "ratio_1024": t1.map(|t| r3(e / (t.1 * 1024.0))),
        "error_bits": bits(&ps.bits()),
    })
}

fn merge(mut a: Value, b: Value) -> Value {
    a.as_object_mut().unwrap().extend(b.as_object().unwrap().clone());
    a
}

/// One fresh proof: (record, verified, length matches the formula).
fn one(ps: &ParamSet, rng: &mut StdRng) -> (Value, bool, bool) {
    let (public, w) = random_statement(ps.shape.n, rng);
    let t = Instant::now();
    let proof = prove(ps, &public, &w, rng).unwrap_or_else(|e| fail(&format!("prove failed: {e:?}")));
    let prove_ms = ms(t.elapsed());
    let t = Instant::now();
    let ok = verify(ps, &public, &proof).is_ok();
    let verify_ms = ms(t.elapsed());
    let info = inspect(ps, &public, &proof);
    let mismatch = info.as_ref().map(|i| ps.proof_len(i.a_mt)) != Some(proof.len());
    let rec = json!({
        "bytes": proof.len(), "a_mt": info.as_ref().map(|i| i.a_mt), "ctrs": info.as_ref().map(|i| i.ctrs.clone()),
        "prove_ms": prove_ms, "verify_ms": verify_ms, "verified": ok,
    });
    (rec, ok, mismatch)
}

fn size(args: &[String]) -> (Value, bool) {
    let (variant, n, n_leaves) = (variant_of(args), num::<usize>(args, "--n", None), leaves_of(args));
    let k: usize = num(args, "--proofs", None);
    let seed: u64 = num(args, "--seed", Some(1));
    let phi = match opt(args, "--phi") {
        Some(_) => num(args, "--phi", None),
        None => ParamSet::best_phi(variant, n, n_leaves).unwrap_or_else(|e| fail(&format!("bad parameters: {e:?}"))).shape.phi,
    };
    let ps = match opt(args, "--s") {
        Some(_) => ParamSet::new(variant, n, phi, n_leaves, num(args, "--s", None)),
        None => ParamSet::best(variant, n, phi, n_leaves),
    }
    .unwrap_or_else(|e| fail(&format!("bad parameters: {e:?}")));
    let mut rng = StdRng::seed_from_u64(seed);
    one(&ps, &mut rng); // untimed warm-up (one-time table setup), not recorded
    let (mut proofs, mut all_ok, mut mismatches) = (Vec::new(), true, 0usize);
    for _ in 0..k {
        let (rec, ok, mm) = one(&ps, &mut rng);
        all_ok &= ok;
        mismatches += mm as usize;
        proofs.push(rec);
    }
    let head = json!({"mode": "size", "warm_up": 1, "seed": seed, "formula_mismatch": mismatches, "proofs": proofs});
    (merge(merge(params(&ps), predicted(&ps)), head), all_ok && mismatches == 0)
}

fn sweep(args: &[String]) -> (Value, bool) {
    let (variant, n, n_leaves) = (variant_of(args), num::<usize>(args, "--n", None), leaves_of(args));
    let seed: u64 = num(args, "--seed", Some(1));
    let mut rng = StdRng::seed_from_u64(seed);
    if let Some(ps) = PHIS.iter().rev().find_map(|&phi| ParamSet::best(variant, n, phi, n_leaves).ok()) {
        one(&ps, &mut rng); // untimed warm-up (one-time table setup), not recorded
    }
    let (mut good, mut run) = (true, |kind: &str, ps: &ParamSet| {
        let (rec, ok, mm) = one(ps, &mut rng);
        let row = json!({
            "kind": kind, "phi": ps.shape.phi, "s": ps.s, "s_prime": ps.s_prime, "eta_decs": ps.eta_decs,
            "bytes": rec["bytes"], "predicted": ps.expected_len().round() as u64,
            "prove_ms": rec["prove_ms"], "verify_ms": rec["verify_ms"], "verified": ok,
        });
        (row, ok && !mm)
    });
    let mut recs = Vec::new();
    for phi in PHIS {
        let Ok(ps) = ParamSet::best(variant, n, phi, n_leaves) else { continue };
        let (row, ok) = run("phi", &ps);
        good &= ok;
        recs.push(row);
    }
    let t1_phi = table1(n).map(|t| t.0).unwrap_or_else(|| ParamSet::best_phi(variant, n, n_leaves).unwrap_or_else(|e| fail(&format!("bad parameters: {e:?}"))).shape.phi);
    let best = ParamSet::best(variant, n, t1_phi, n_leaves).unwrap_or_else(|e| fail(&format!("bad parameters: {e:?}")));
    for s in (best.s.saturating_sub(20).max(1)..=best.s + 20).step_by(2) {
        let Ok(ps) = ParamSet::new(variant, n, t1_phi, n_leaves, s) else { continue };
        let (row, ok) = run("s", &ps);
        good &= ok;
        recs.push(row);
    }
    (json!({"mode": "sweep", "warm_up": 1, "variant": name(variant), "n": n, "N": n_leaves, "seed": seed, "table1_phi": t1_phi, "records": recs}), good)
}

/// The toy set of spec 8.1 (z-free, n = 1, phi = 12, N = 1024, s = 32, s' = 2, eta_decs = 22), built
/// without the test feature: the canonical set for s = 32 with the two forced values replaced.
fn toy() -> ParamSet {
    let ps = ParamSet::new(Variant::ZFree, 1, 12, 1024, 32).expect("toy parameters");
    ParamSet { s_prime: 2, eta_decs: 22, ..ps }
}

fn info() -> (Value, bool) {
    let m = matrices();
    let ones: Vec<usize> = [&m.off, &m.left, &m.right].iter().map(|s| s.rows.iter().map(|r| r.len()).sum()).collect();
    let constants = json!({
        "l_x": LX, "k_over_i": ETA, "n_m": N_M, "m_lcs": M_LCS, "masks": {"count": 16, "bits": 128},
        "a_matrix_ones": {"a_off": ones[0], "a_left": ones[1], "a_right": ones[2]}, "counters": "0..=255",
        "pfx": {"z-free": "M2P-D3a-v1 01", "z-committed": "M2P-D3a-v1 02"}, "phis": PHIS, "m": "D = 24 / phi",
    });
    let mut rows = Vec::new();
    for variant in [Variant::ZFree, Variant::ZCommitted] {
        for n_leaves in [2048, 1024, 512] {
            for (n, phi, _) in TABLE1 {
                let ps = ParamSet::best(variant, n, phi, n_leaves).expect("table 1 row");
                let bp = ParamSet::best_phi(variant, n, n_leaves).expect("best phi");
                let best_phi = json!({"phi": bp.shape.phi, "s": bp.s, "s_prime": bp.s_prime, "expected_bytes": bp.expected_len().round() as u64});
                rows.push(merge(merge(params(&ps), predicted(&ps)), json!({"best_phi": best_phi})));
            }
        }
    }
    let t = toy();
    let toy_row = merge(params(&t), json!({"d_q": t.d_q(), "forced": ["s_prime", "eta_decs"], "error_bits": bits(&t.bits())}));
    (json!({"mode": "info", "constants": constants, "rows": rows, "toy": toy_row}), true)
}

/// Warm-up proof (untimed, not recorded), then `k` fresh proofs: (records, all verified, length mismatches).
/// `mk` makes a statement, `prove` and `verify` are the mode's, `info` gives (a_MT, counters) of a proof.
fn run256<P, W>(
    ps: &ParamSet, k: usize, seed: u64, mk: impl Fn(&mut StdRng) -> (P, W),
    prove: impl Fn(&P, &W, &mut StdRng) -> Result<Vec<u8>, String>, verify: impl Fn(&P, &[u8]) -> bool,
    info: impl Fn(&P, &[u8]) -> Option<(usize, Vec<u8>)>,
) -> (Vec<Value>, bool, usize) {
    let mut rng = StdRng::seed_from_u64(seed);
    let (p, w) = mk(&mut rng);
    prove(&p, &w, &mut rng).unwrap_or_else(|e| fail(&format!("prove failed: {e}")));
    let (mut recs, mut all_ok, mut mismatches) = (Vec::new(), true, 0usize);
    for _ in 0..k {
        let (p, w) = mk(&mut rng);
        let t = Instant::now();
        let proof = prove(&p, &w, &mut rng).unwrap_or_else(|e| fail(&format!("prove failed: {e}")));
        let prove_ms = ms(t.elapsed());
        let t = Instant::now();
        let ok = verify(&p, &proof);
        let verify_ms = ms(t.elapsed());
        let info = info(&p, &proof);
        let mismatch = info.as_ref().map(|i| ps.proof_len(i.0)) != Some(proof.len());
        all_ok &= ok;
        mismatches += mismatch as usize;
        recs.push(json!({
            "bytes": proof.len(), "a_mt": info.as_ref().map(|i| i.0), "ctrs": info.as_ref().map(|i| i.1.clone()),
            "prove_ms": prove_ms, "verify_ms": verify_ms, "verified": ok,
        }));
    }
    (recs, all_ok, mismatches)
}

/// Mean bytes and its ratio to the expected length (design 11's 10 percent rule).
fn mean_ratio(ps: &ParamSet, recs: &[Value]) -> Value {
    if recs.is_empty() {
        return json!({"mean_bytes": null, "ratio_to_predicted": null});
    }
    let mean = recs.iter().map(|r| r["bytes"].as_f64().unwrap()).sum::<f64>() / recs.len() as f64;
    json!({"mean_bytes": r2(mean), "ratio_to_predicted": r3(mean / ps.expected_len())})
}

fn ps_tx(phi: usize, n_leaves: usize, s: Option<usize>) -> ParamSet {
    match s {
        Some(s) => ParamSet::tx(phi, n_leaves, s),
        None => ParamSet::best_tx(phi, n_leaves),
    }
    .unwrap_or_else(|e| fail(&format!("bad parameters: {e:?}")))
}

/// The best phi for N: smallest expected length, first phi on a tie.
fn best_tx_phi(n_leaves: usize) -> ParamSet {
    PHIS.iter().map(|&phi| ps_tx(phi, n_leaves, None)).reduce(|a, b| if b.expected_len() < a.expected_len() { b } else { a }).unwrap()
}

fn tx_size(args: &[String]) -> (Value, bool) {
    let l: u32 = num(args, "--log-n", None);
    if !(9..=12).contains(&l) {
        fail("--log-n must be in 9..=12");
    }
    let n_leaves = 1usize << l;
    let (k, seed, msg_len): (usize, u64, usize) = (num(args, "--proofs", None), num(args, "--seed", Some(1)), num(args, "--msg-len", Some(32)));
    let phi = match opt(args, "--phi") {
        Some(_) => num(args, "--phi", None),
        None => best_tx_phi(n_leaves).shape.phi,
    };
    let s = opt(args, "--s").map(|_| num::<usize>(args, "--s", None));
    let ps = ps_tx(phi, n_leaves, s);
    let (recs, ok, mm) = run256(
        &ps, k, seed, |rng| random_tx(rng, msg_len),
        |p, w, rng| prove_tx(&ps, p, w, rng).map_err(|e| format!("{e:?}")),
        |p, proof| verify_tx(&ps, p, proof).is_ok(),
        |p, proof| inspect_tx(&ps, p, proof).map(|i| (i.a_mt, i.ctrs)),
    );
    let head = json!({"mode": "tx-size", "warm_up": 1, "seed": seed, "msg_len": msg_len, "formula_mismatch": mm});
    let head = merge(head, mean_ratio(&ps, &recs));
    (merge(merge(merge(params(&ps), predicted(&ps)), head), json!({"proofs": recs})), ok && mm == 0)
}

fn plain_size(args: &[String]) -> (Value, bool) {
    let (variant, n, n_leaves) = (variant_of(args), num::<usize>(args, "--n", None), leaves_of(args));
    let (k, seed): (usize, u64) = (num(args, "--proofs", None), num(args, "--seed", Some(1)));
    let bad = |e| fail(&format!("bad parameters: {e:?}"));
    let phi = match opt(args, "--phi") {
        Some(_) => num(args, "--phi", None),
        None => ParamSet::best_phi_plain256(variant, n, n_leaves).unwrap_or_else(bad).shape.phi,
    };
    let ps = match opt(args, "--s") {
        Some(_) => ParamSet::plain256(variant, n, phi, n_leaves, num(args, "--s", None)),
        None => ParamSet::best_plain256(variant, n, phi, n_leaves),
    }
    .unwrap_or_else(bad);
    let (recs, ok, mm) = run256(
        &ps, k, seed, |rng| random_statement(n, rng),
        |p, w, rng| prove_plain(&ps, p, w, rng).map_err(|e| format!("{e:?}")),
        |p, proof| verify_plain(&ps, p, proof).is_ok(),
        |p, proof| inspect_plain(&ps, p, proof).map(|i| (i.a_mt, i.ctrs)),
    );
    let x_gf128 = ParamSet::best(variant, n, phi, n_leaves).ok().map(|d| r3(ps.expected_len() / d.expected_len()));
    let head = json!({"mode": "plain-size", "warm_up": 1, "seed": seed, "formula_mismatch": mm, "x_gf128": x_gf128});
    let head = merge(head, mean_ratio(&ps, &recs));
    (merge(merge(merge(params(&ps), predicted(&ps)), head), json!({"proofs": recs})), ok && mm == 0)
}

/// Spec 5.5's byte budget: the items of 5.1 that `fixed_len` sums, plus the expected siblings.
fn budget(ps: &ParamSet) -> Value {
    let (kb, s, sp, ed) = (ps.proto.kb(), ps.s, ps.s_prime, ps.eta_decs);
    json!({
        "decs_root_h_r": 64, "tau_prime_elements": kb * ps.shape.tau_prime, "shat": 16 * kb, "q": kb * (2 * s + sp),
        "p_plus": 2 * sp * (ps.n_rows + ps.n_m()), "md": 2 * sp * ed, "r_s": 2 * s * ed, "tapes": 16 * sp,
        "counters": ps.shape.l_star, "siblings_expected": r2(32.0 * ps.a_mt_expected()),
    })
}

fn tx_info() -> (Value, bool) {
    let p = ps_tx(4, 4096, None);
    let mb = p.shape.mask_bits;
    let constants = json!({
        "n": N_TX, "l_p": L_P, "omega_v": OMEGA_V, "rows_used": ROWS_USED, "masks": {"count": 16, "bits": mb}, "w_star_offset": 16 * mb,
        "k_over_i": p.eta(), "n_m": p.n_m(), "kappa": mb.trailing_zeros(), "sigma": 8, "m_lcs": M_LCS, "counters": "0..=255", "k_bytes": p.proto.kb(), "digest_bytes": 32,
        "pfx": {"tx": "M2P-D3b-v1 01", "plain z-free": "M2P-D3b-v1 11", "plain z-committed": "M2P-D3b-v1 12"}, "phis": PHIS, "leaves": TX_LEAVES,
        "m": "D + 1 (tx), D (plain)",
    });
    let table_2_6: Vec<Value> = PHIS.iter().map(|&phi| {
        let ps = ps_tx(phi, 4096, None);
        let sh = &ps.shape;
        json!({
            "phi": phi, "D": sh.d, "l_z": sh.l_z, "omega_f": sh.omega_f, "omega_p": sh.omega_p, "omega_i": sh.omega_i, "l_star": sh.l_star,
            "l_w": sh.l_w, "per_layer": 3 * (LX + sh.l_z) + 25, "tau": sh.tau, "m": sh.m, "tau_prime": sh.tau_prime, "omega_lcs": ps.omega_lcs,
        })
    }).collect();
    let grid: Vec<Value> = TX_LEAVES.iter().flat_map(|&nl| PHIS.iter().map(move |&phi| (nl, phi))).map(|(nl, phi)| {
        let ps = ps_tx(phi, nl, None);
        json!({"N": nl, "phi": phi, "s": ps.s, "expected_bytes": ps.expected_len().round() as u64})
    }).collect();
    let best: Vec<Value> = TX_LEAVES.iter().map(|&nl| {
        let ps = best_tx_phi(nl);
        merge(merge(params(&ps), predicted(&ps)), json!({"byte_budget": budget(&ps)}))
    }).collect();
    let rows: Vec<Value> = TABLE1.iter().map(|&(n, phi, _)| {
        let ps = ParamSet::best_plain256(Variant::ZFree, n, phi, 2048).expect("table 1 row");
        let bp = ParamSet::best_phi_plain256(Variant::ZFree, n, 2048).expect("best phi");
        let x = ParamSet::best(Variant::ZFree, n, phi, 2048).ok().map(|d| r3(ps.expected_len() / d.expected_len()));
        let best_phi = json!({"phi": bp.shape.phi, "s": bp.s, "expected_bytes": bp.expected_len().round() as u64});
        merge(merge(params(&ps), predicted(&ps)), json!({"x_gf128": x, "best_phi": best_phi, "min_bits": r2(ps.bits().min())}))
    }).collect();
    let t = ParamSet { s_prime: 2, eta_decs: 22, ..ps_tx(4, 1024, Some(32)) };
    let toy = merge(params(&t), json!({"d_q": t.d_q(), "forced": ["s_prime", "eta_decs"], "error_bits": bits(&t.bits())}));
    let chosen = ParamSet::best_tx_global();
    (json!({"mode": "tx-info", "constants": constants, "table_2_6": table_2_6, "grid": grid, "chosen": {"phi": chosen.shape.phi, "N": chosen.n_leaves, "s": chosen.s}, "best_per_n": best, "table1_256": rows, "toy": toy}), true)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (out, good) = match args.first().map(String::as_str) {
        Some("info") => info(),
        Some("size") => size(&args),
        Some("sweep") => sweep(&args),
        Some("tx-info") => tx_info(),
        Some("tx-size") => tx_size(&args),
        Some("plain-size") => plain_size(&args),
        _ => fail("unknown or missing mode"),
    };
    println!("{}", serde_json::to_string_pretty(&out).unwrap());
    if !good {
        std::process::exit(1);
    }
}
