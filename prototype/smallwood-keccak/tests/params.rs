use smallwood_keccak::params::*;
use Variant::{ZCommitted, ZFree};

// (n, phi, s, s', eta_decs, n_rows, tau', l*, omega_I, a_MT worst, expected, worst, paper formula)
type Row = (usize, usize, usize, usize, usize, usize, usize, u32, usize, usize, usize, usize, usize);
const Z2048: [Row; 7] = [
    (1, 12, 23, 25, 29, 126, 196, 11, 1312, 157, 19316, 19911, 18649),
    (2, 12, 31, 27, 32, 134, 206, 12, 2496, 167, 21984, 22640, 21284),
    (5, 8, 36, 28, 34, 177, 289, 12, 4048, 172, 26979, 27668, 26263),
    (10, 6, 40, 29, 36, 226, 382, 13, 5968, 177, 32598, 33321, 31865),
    (20, 4, 50, 31, 39, 243, 542, 13, 7808, 187, 39160, 39957, 38395),
    (50, 3, 61, 33, 43, 331, 730, 14, 14328, 196, 51436, 52280, 50638),
    (100, 2, 72, 35, 46, 376, 1066, 15, 18528, 204, 63762, 64627, 62931),
];
const AMT_EXP: [f64; 7] = [138.4, 146.5, 150.5, 154.4, 162.1, 169.6, 177.0];

#[test]
fn z_free_2048_rows() {
    for (i, r) in Z2048.iter().enumerate() {
        let ps = ParamSet::best(ZFree, r.0, r.1, 2048).unwrap();
        assert_eq!(ps.s, r.2, "s row {i}");
        assert_eq!(ps.s_prime, r.3, "s' row {i}");
        assert_eq!(ps.eta_decs, r.4, "eta_decs row {i}");
        assert_eq!(ps.n_rows, r.5, "n_rows row {i}");
        assert_eq!(ps.shape.tau_prime, r.6, "tau' row {i}");
        assert_eq!(ps.shape.l_star, r.7, "l* row {i}");
        assert_eq!(ps.shape.omega_i, r.8, "omega_I row {i}");
        assert_eq!(ps.a_mt_worst(), r.9, "a_MT worst row {i}");
        assert_eq!(ps.expected_len().round() as usize, r.10, "expected row {i}");
        assert_eq!(ps.worst_len(), r.11, "worst row {i}");
        assert_eq!(ps.paper_formula().round() as usize, r.12, "paper row {i}");
        assert!((ps.a_mt_expected() - AMT_EXP[i]).abs() <= 0.05 + 1e-9, "a_MT expected row {i}");
        assert_eq!(ParamSet::best_phi(ZFree, r.0, 2048).unwrap().shape.phi, r.1, "best phi row {i}");
        assert_eq!(ParamSet::best_phi(ZCommitted, r.0, 2048).unwrap().shape.phi, r.1, "best phi (z-committed) row {i}");
    }
}

#[test]
fn shapes_2_6() {
    // (l_g, l_k, l_z, b, omega_f, omega_p, omega_i, l_star, l_w, tau)
    let want: [(u32, u32, u32, usize, usize, usize, usize, u32, u32, usize); 7] = [
        (4, 0, 4, 18944, 18944, 1184, 1312, 11, 15, 193),
        (4, 1, 5, 18944, 37888, 2368, 2496, 12, 16, 203),
        (3, 3, 6, 12544, 62720, 3920, 4048, 12, 16, 285),
        (3, 4, 7, 9344, 93440, 5840, 5968, 13, 17, 377),
        (2, 5, 7, 6144, 122880, 7680, 7808, 13, 17, 535),
        (2, 6, 8, 4544, 227200, 14200, 14328, 14, 18, 721),
        (1, 7, 8, 2944, 294400, 18400, 18528, 15, 19, 1053),
    ];
    let omega_lcs = [2880, 4144, 6360, 9024, 12144, 20168, 27056];
    let tp_c = [(5, 293), (20, 546), (50, 734)];
    for (i, r) in Z2048.iter().enumerate() {
        let sh = Shape::new(ZFree, r.0, r.1);
        let w = want[i];
        let got = (sh.l_g, sh.l_k, sh.l_z, sh.b, sh.omega_f, sh.omega_p, sh.omega_i, sh.l_star, sh.l_w, sh.tau);
        assert_eq!(got, w, "row {i}");
        assert_eq!(sh.l_slots(), 11 + w.2);
        assert_eq!(sh.d, 24 / r.1);
        assert_eq!(sh.m, sh.d);
        assert_eq!(ParamSet::best(ZFree, r.0, r.1, 2048).unwrap().omega_lcs, omega_lcs[i], "omega_lcs row {i}");
        let c = Shape::new(ZCommitted, r.0, r.1);
        assert_eq!(c.b, w.3 + 1344, "z-committed b row {i}");
        let want_tp = tp_c.iter().find(|x| x.0 == r.0).map_or(r.6, |x| x.1);
        assert_eq!(c.tau_prime, want_tp, "z-committed tau' row {i}");
    }
    assert_eq!(Variant::ZFree.code(), 1);
    assert_eq!(Variant::ZCommitted.code(), 2);
}

#[test]
fn z_free_1024_512() {
    let t1024 = [(24, 32, 21421), (29, 34, 24736), (37, 37, 30730), (45, 40, 37481), (50, 42, 45495), (59, 45, 61072), (70, 49, 76385)];
    let t512 = [(26, 47, 25846), (26, 47, 30613), (32, 52, 39261), (37, 57, 49322), (40, 60, 61509), (50, 70, 87620), (54, 74, 112023)];
    let bp512 = [(12, 25846), (8, 30460), (6, 39245), (4, 48677), (4, 61509), (2, 84936), (2, 112023)];
    for (i, r) in Z2048.iter().enumerate() {
        for (nl, t) in [(1024, t1024[i]), (512, t512[i])] {
            let ps = ParamSet::best(ZFree, r.0, r.1, nl).unwrap();
            assert_eq!((ps.s, ps.s_prime, ps.expected_len().round() as usize), t, "N {nl} row {i}");
        }
        let b = ParamSet::best_phi(ZFree, r.0, 512).unwrap();
        assert_eq!((b.shape.phi, b.expected_len().round() as usize), bp512[i], "best phi 512 row {i}");
        assert_eq!(ParamSet::best_phi(ZFree, r.0, 1024).unwrap().shape.phi, r.1, "best phi 1024 row {i}");
    }
}

#[test]
fn z_committed_rows() {
    let e = [
        (2048, [19466, 22308, 27772, 33770, 41395, 55860, 71952]),
        (1024, [21677, 25144, 31757, 39001, 48398, 67349, 87885]),
        (512, [26128, 31177, 40782, 51939, 66587, 99311, 134963]),
    ];
    for (nl, v) in e {
        for (i, r) in Z2048.iter().enumerate() {
            let ps = ParamSet::best(ZCommitted, r.0, r.1, nl).unwrap();
            assert_eq!(ps.expected_len().round() as usize, v[i], "N {nl} row {i}");
        }
    }
}

#[test]
fn error_bits_6_1() {
    let decs = [134.40, 130.44, 132.50, 140.17, 131.90, 137.89, 130.56];
    let lcs_open = [128.62, 128.79, 128.21, 128.80, 128.60, 128.16, 128.10];
    let lin = [126.00, 126.00, 125.42, 125.00, 124.42, 124.00, 123.42];
    let outp = [124.09, 124.00, 123.91, 123.83, 123.83, 123.75, 123.75];
    let close = |a: f64, b: f64, what: &str, i: usize| assert!((a - b).abs() <= 0.01, "{what} row {i}: {a} vs {b}");
    for (i, r) in Z2048.iter().enumerate() {
        let b = ParamSet::best(ZFree, r.0, r.1, 2048).unwrap().bits();
        close(b.decs, decs[i], "decs", i);
        close(b.lcs_open, lcs_open[i], "lcs_open", i);
        close(b.linearization, lin[i], "linearization", i);
        close(b.out_point, outp[i], "out_point", i);
        close(b.level1_round, 126.42, "level1_round", i);
        close(b.deg2_round, 127.0, "deg2_round", i);
        close(b.ringswitch_batch, 125.19, "ringswitch_batch", i);
        close(b.lcs_gamma, 128.0, "lcs_gamma", i);
        close(b.batch_alpha, 128.0, "batch_alpha", i);
        close(b.merge_gamma, 128.0, "merge_gamma", i);
        close(b.min(), if i == 6 { 123.42 } else { outp[i] }, "min", i);
    }
}

#[test]
fn rules_and_toy() {
    assert_eq!(rule_r1(1024, 32), Some(36));
    assert_eq!(rule_r2(1024, 32, 2), 22);
    let ps = ParamSet::forced_TEST_ONLY(ZFree, 1, 12, 1024, 32, 2, 22).unwrap();
    assert_eq!((ps.n_rows, ps.d_p(), ps.d_q()), (90, 33, 65));
    assert_eq!(ps.n_tot(), 106);
}

#[test]
fn validation_1_4() {
    let new = |n, phi, nl, s| ParamSet::new(ZFree, n, phi, nl, s).map(|_| ());
    assert_eq!(new(0, 12, 2048, 23), Err(ParamError::N));
    assert_eq!(new((1 << 20) + 1, 12, 2048, 23), Err(ParamError::N));
    assert_eq!(new(1, 5, 2048, 23), Err(ParamError::Phi));
    for nl in [256, 1000, 32768] {
        assert_eq!(new(1, 12, nl, 23), Err(ParamError::Leaves));
    }
    assert_eq!(new(1, 12, 2048, 0), Err(ParamError::S));
    assert_eq!(new(1, 12, 2048, 1025), Err(ParamError::S));
    assert_eq!(new(1, 12, 512, 300), Err(ParamError::NoSPrime));
    assert!(ParamSet::new(ZFree, 1, 24, 512, 8).is_ok());
    assert!(ParamSet::new(ZFree, 1, 1, 512, 8).is_ok());
    assert_eq!(
        ParamSet::forced_TEST_ONLY(ZFree, 1, 12, 512, 8, 505, 22).map(|_| ()),
        Err(ParamError::SAboveLimit)
    );
}

mod common;
use common::{kat_public, no_panic, p1};
use smallwood_keccak::error::Reject;
use smallwood_keccak::proof::parse_fixed;
use smallwood_keccak::verify;

#[test]
fn shared_constants() {
    assert_eq!(HEAD, 4);
    assert_eq!(IOTA, 4);
    assert_eq!(SLOT_X, 2048);
}

#[test]
fn hand_built_zero_s() {
    let x = ParamSet { s: 0, s_prime: 0, ..p1() };
    assert_eq!((x.d_p(), x.d_q()), (0, 0));
    assert_eq!(no_panic(|| verify(&x, &kat_public(), &[0; 64])), Err(Reject::Params(ParamError::NotCanonical)));
    assert!(matches!(no_panic(|| parse_fixed(&x, &[0; 64])), Err(Reject::Length)));
}
