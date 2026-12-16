//! D3b modes, shapes, size formula and searches (spec 1.2-1.4, 1.6, 2.6, 5.5, 6.1, 8.1, 11). Every number is the spec's.
use smallwood_keccak::hash::{h, pfx};
use smallwood_keccak::params::*;
use Variant::{ZCommitted, ZFree};

fn close(a: f64, b: f64, tol: f64, what: &str) {
    assert!((a - b).abs() <= tol, "{what}: {a} vs {b}");
}

#[test]
fn pfx_bytes() {
    assert_eq!(&Proto::D3a(ZFree).pfx(), b"M2P-D3a-v1\x01");
    assert_eq!(&Proto::D3a(ZCommitted).pfx(), b"M2P-D3a-v1\x02");
    assert_eq!(&Proto::Plain256(ZFree).pfx(), b"M2P-D3b-v1\x11");
    assert_eq!(&Proto::Plain256(ZCommitted).pfx(), b"M2P-D3b-v1\x12");
    assert_eq!(&Proto::Tx.pfx(), b"M2P-D3b-v1\x01");
    assert_eq!(pfx(ZFree), pfx(Proto::D3a(ZFree)));
    assert_eq!(h(ZFree, 0x10, &[b"abc"]), h(Proto::D3a(ZFree), 0x10, &[b"abc"]));
    assert_ne!(h(Proto::Tx, 0x10, &[b"abc"]), h(Proto::Plain256(ZFree), 0x10, &[b"abc"]));
    let widths = |p: Proto| (p.kb(), p.eta(), p.mask_bits(), p.variant());
    assert_eq!(widths(Proto::D3a(ZCommitted)), (16, 8, 128, ZCommitted));
    assert_eq!(widths(Proto::Plain256(ZCommitted)), (32, 16, 256, ZCommitted));
    assert_eq!(widths(Proto::Tx), (32, 16, 256, ZFree));
}

#[test]
fn tx_shapes_2_6() {
    // phi: (D, l_Z, omega_F, omega', omega_I, l*, l_w, tau, m, tau', omega_I + 16 tau')
    let want = [
        (1, (24, 7, 53_696, 3_356, 3_612, 12, 16, 2_001, 25, 2_027, 36_044)),
        (2, (12, 8, 175_296, 10_956, 11_212, 14, 18, 1_097, 13, 1_111, 28_988)),
        (3, (8, 9, 296_896, 18_556, 18_812, 15, 19, 797, 9, 807, 31_724)),
        (4, (6, 9, 418_496, 26_156, 26_412, 15, 19, 627, 7, 635, 36_572)),
        (6, (4, 10, 661_696, 41_356, 41_612, 16, 20, 473, 5, 479, 49_276)),
        (8, (3, 10, 904_896, 56_556, 56_812, 16, 20, 385, 4, 390, 63_052)),
        (12, (2, 11, 1_391_296, 86_956, 87_212, 17, 21, 307, 3, 311, 92_188)),
        (24, (1, 12, 2_850_496, 178_156, 178_412, 18, 22, 223, 2, 226, 182_028)),
    ];
    for (phi, w) in want {
        let sh = Shape::of(Proto::Tx, N_TX, phi);
        let got = (sh.d, sh.l_z, sh.omega_f, sh.omega_p, sh.omega_i, sh.l_star, sh.l_w, sh.tau, sh.m, sh.tau_prime, sh.omega_i + 16 * sh.tau_prime);
        assert_eq!(got, w, "phi {phi}");
        assert_eq!((sh.n, sh.l_k, sh.l_p, sh.mask_bits, sh.variant, sh.proto), (76, 7, 15, 256, ZFree, Proto::Tx));
        assert_eq!(sh.b, 1600 * (phi - 1));
    }
    assert_eq!((N_TX, L_P, OMEGA_V, ROWS_USED, TX_LEAVES), (76, 15, 53_696, 16_578, [512, 1024, 2048, 4096]));
}

#[test]
fn tx_grid_5_5() {
    let grid = [
        (512, [189_932, 141_234, 139_055, 146_871, 176_660, 211_552, 288_945, 531_247]),
        (1024, [141_582, 102_427, 96_567, 97_825, 109_421, 124_283, 157_542, 259_236]),
        (2048, [124_557, 88_387, 81_320, 80_506, 86_937, 95_782, 115_720, 174_230]),
        (4096, [116_270, 81_264, 73_831, 72_067, 76_092, 82_492, 97_523, 140_547]),
    ];
    for (n, row) in grid {
        for (phi, want) in PHIS.into_iter().zip(row) {
            let ps = ParamSet::best_tx(phi, n).unwrap();
            assert_eq!(ps.expected_len().round() as usize, want, "N {n} phi {phi}");
            assert!(ps.s < 1024);
        }
    }
}

#[test]
fn tx_best_per_n() {
    // N: (phi, s, s', eta_decs, n_rows, tau', a_MT exp, a_MT worst, fixed, expected, worst)
    let want = [
        (512, (3, 54, 74, 34, 588, 807, 161.5, 202, 133_887, 139_055, 140_351)),
        (1024, (3, 70, 49, 42, 454, 807, 178.0, 211, 90_871, 96_567, 97_623)),
        (2048, (4, 72, 35, 46, 508, 635, 177.0, 204, 74_843, 80_506, 81_371)),
        (4096, (4, 79, 28, 53, 463, 635, 177.9, 200, 66_373, 72_067, 72_773)),
    ];
    for (n, w) in want {
        let best = PHIS.into_iter().map(|phi| ParamSet::best_tx(phi, n).unwrap()).min_by(|a, b| a.expected_len().total_cmp(&b.expected_len())).unwrap();
        let got = (best.shape.phi, best.s, best.s_prime, best.eta_decs, best.n_rows, best.shape.tau_prime);
        assert_eq!(got, (w.0, w.1, w.2, w.3, w.4, w.5), "N {n}");
        close(best.a_mt_expected(), w.6, 0.05, "a_MT expected");
        assert_eq!((best.a_mt_worst(), best.fixed_len(), best.expected_len().round() as usize, best.worst_len()), (w.7, w.8, w.9, w.10), "N {n}");
    }
    assert_eq!(ParamSet::best_tx_global(), ParamSet::tx(4, 4096, 79).unwrap());
}

#[test]
fn tx_chosen_set() {
    let ps = ParamSet::tx(4, 4096, 79).unwrap();
    assert_eq!(ps.proto, Proto::Tx);
    assert_eq!((ps.d_p(), ps.d_q(), ps.n_m(), ps.n_tot(), ps.shape.m, ps.shape.l_p), (106, 185, 32, 495, 7, 15));
    assert_eq!(ps.eta(), 16);
    assert_eq!(ps.omega_lcs, 36_572);
    assert_eq!(ps.paper_formula().round() as usize, 70_644);
    let budget = [64, 32, 16_320, 1_536, 1_216, 15, 512, 960, 256, 5_952, 27_720, 2_968, 8_374, 448];
    assert_eq!(budget.iter().sum::<usize>(), 66_373);
    assert_eq!(ps.fixed_len(), 66_373);
    assert_eq!(ps.fixed_len_checked(), Some(66_373));
    assert_eq!(ps.worst_len(), 72_773);
}

#[test]
fn tx_error_bits_6_1() {
    let b = ParamSet::tx(4, 4096, 79).unwrap().bits();
    close(b.decs, 132.47, 0.01, "decs");
    close(b.lcs_open, 128.09, 0.01, "lcs_open");
    close(b.linearization, 252.19, 0.01, "linearization");
    close(b.out_point, 251.68, 0.01, "out_point");
    close(b.level1_round, 254.42, 0.01, "level1_round");
    close(b.deg2_round, 255.0, 0.01, "deg2_round");
    close(b.ringswitch_batch, 253.0, 0.01, "ringswitch_batch");
    close(b.l2last_plus_tau.unwrap(), 251.91, 0.01, "l2last_plus_tau");
    close(b.pc_round.unwrap(), 254.42, 0.01, "pc_round");
    close(b.tail_round.unwrap(), 247.0, 0.01, "tail_round");
    assert_eq!((b.lcs_gamma, b.batch_alpha, b.merge_gamma), (256.0, 256.0, 256.0));
    close(b.min(), 128.09, 0.01, "min");
    let b2 = ParamSet::best_tx(4, 2048).unwrap().bits();
    close(b2.min(), 128.10, 0.01, "min N 2048");
    close(b2.decs, 130.56, 0.01, "decs N 2048");
    let mut low = (f64::INFINITY, 0, 0);
    for n in TX_LEAVES {
        for phi in PHIS {
            let ps = ParamSet::best_tx(phi, n).unwrap();
            let m = ps.bits().min();
            assert!(m >= 128.0, "N {n} phi {phi}: {m}");
            if m < low.0 {
                low = (m, n, ps.s);
            }
        }
    }
    close(low.0, 128.06, 0.01, "lowest min");
    assert_eq!((low.1, low.2), (1024, 70));
}

#[test]
fn plain256_rows_5_5() {
    // (n, phi, s, s', eta_decs, n_rows, tau', l*, omega_I, a_MT exp, worst, expected, worst bytes, ratio to K128, best phi, its bytes, min bits)
    #[rustfmt::skip]
    let want = [
        (1, 12, 27, 26, 31, 170, 196, 11, 1_440, 142.5, 162, 28_185, 28_809, 1.459, 24, 26_450, 128.57),
        (2, 12, 31, 27, 32, 191, 206, 12, 2_624, 146.5, 167, 30_902, 31_558, 1.406, 12, 30_902, 128.79),
        (5, 8, 36, 28, 34, 247, 293, 13, 4_176, 150.5, 172, 38_404, 39_093, 1.423, 12, 37_476, 128.21),
        (10, 6, 45, 30, 38, 272, 382, 13, 6_096, 158.3, 182, 46_138, 46_897, 1.415, 8, 44_488, 128.62),
        (20, 4, 50, 31, 39, 333, 542, 13, 7_936, 162.1, 187, 56_756, 57_553, 1.449, 6, 54_184, 128.60),
        (50, 3, 66, 34, 44, 396, 730, 14, 14_456, 173.3, 200, 73_256, 74_110, 1.424, 4, 70_589, 128.04),
        (100, 2, 72, 35, 46, 496, 1_066, 15, 18_656, 177.0, 204, 93_458, 94_323, 1.466, 3, 88_572, 128.10),
    ];
    for w in want {
        let ps = ParamSet::best_plain256(ZFree, w.0, w.1, 2048).unwrap();
        assert_eq!(ps.proto, Proto::Plain256(ZFree));
        let got = (ps.s, ps.s_prime, ps.eta_decs, ps.n_rows, ps.shape.tau_prime, ps.shape.l_star, ps.shape.omega_i);
        assert_eq!(got, (w.2, w.3, w.4, w.5, w.6, w.7, w.8), "n {}", w.0);
        close(ps.a_mt_expected(), w.9, 0.05, "a_MT expected");
        assert_eq!((ps.a_mt_worst(), ps.expected_len().round() as usize, ps.worst_len()), (w.10, w.11, w.12), "n {}", w.0);
        let k128 = ParamSet::best(ZFree, w.0, w.1, 2048).unwrap();
        close(ps.expected_len() / k128.expected_len(), w.13, 0.001, "ratio");
        let bp = ParamSet::best_phi_plain256(ZFree, w.0, 2048).unwrap();
        assert_eq!((bp.shape.phi, bp.expected_len().round() as usize), (w.14, w.15), "best phi n {}", w.0);
        let bits = ps.bits();
        close(bits.min(), w.16, 0.01, "min bits");
        close(bits.tail_round.unwrap(), 247.0, 0.01, "tail_round");
        close(bits.l2last_plus_gamma.unwrap(), 254.42, 0.01, "row 8+9");
        assert!(bits.l2last_plus_gamma.unwrap() > bits.min());
        assert!(bits.l2last_plus_tau.is_none() && bits.pc_round.is_none());
    }
}

#[test]
fn validation_1_4_tx() {
    assert_eq!(ParamSet::tx(5, 512, 8), Err(ParamError::Phi));
    for n in [256, 1000, 8192] {
        assert_eq!(ParamSet::tx(4, n, 8), Err(ParamError::Leaves), "N {n}");
    }
    assert_eq!(ParamSet::tx(4, 512, 0), Err(ParamError::S));
    assert_eq!(ParamSet::tx(4, 512, 1025), Err(ParamError::S));
    assert_eq!(ParamSet::tx(4, 512, 300), Err(ParamError::NoSPrime));
    assert!(ParamSet::tx(4, 512, 8).is_ok());
    let f = ParamSet::forced_tx_TEST_ONLY(4, 1024, 32, 2, 22).unwrap();
    assert_eq!((f.eta_decs, f.n_rows, f.d_q()), (22, 1143, 65));
    assert_eq!(rule_r2(1024, 32, 2), 22);
    assert_eq!(ParamSet::plain256(ZFree, 0, 4, 2048, 10), Err(ParamError::N));
    assert_eq!(ParamSet::plain256(ZFree, 10, 4, 2048, 0), Err(ParamError::S));
    assert!(ParamSet::plain256(ZCommitted, 10, 4, 2048, 10).is_ok());
}

#[test]
fn d3a_shapes_unchanged() {
    for (n, phi, _) in TABLE1 {
        for v in [ZFree, ZCommitted] {
            assert_eq!(Shape::of(Proto::D3a(v), n, phi), Shape::new(v, n, phi));
            let sh = Shape::new(v, n, phi);
            assert_eq!((sh.proto, sh.l_p, sh.mask_bits, sh.m), (Proto::D3a(v), 0, 128, sh.d));
            let ps = ParamSet::new(v, n, phi, 2048, 40).unwrap();
            assert_eq!(ps.proto, Proto::D3a(v));
            let (s, sp, ed) = (ps.s, ps.s_prime, ps.eta_decs);
            let before = 64 + 16 * (sh.tau_prime + 16 + 2 * s + sp) + sh.l_star as usize + 2 * sp * (ps.n_rows + 16 + ed) + 2 * s * ed + 16 * sp;
            assert_eq!((ps.fixed_len(), ps.fixed_len_checked(), ps.n_m(), ps.eta()), (before, Some(before), 16, 8));
            assert_eq!(ps.omega_lcs, sh.omega_i + 8 * sh.tau_prime);
            let b = ps.bits();
            assert!(b.tail_round.is_none() && b.l2last_plus_gamma.is_none() && b.l2last_plus_tau.is_none() && b.pc_round.is_none());
            close(b.ringswitch_batch, 128.0 - 7f64.log2(), 1e-9, "D3a ringswitch");
            // the same statement at GF(2^256)
            let p = ParamSet::plain256(v, n, phi, 2048, 40).unwrap();
            assert_eq!((p.n_m(), p.eta(), p.shape.omega_i), (32, 16, sh.omega_p + 256));
        }
    }
}

#[test]
fn tx_gate_accepts_only_phi_3_and_4() {
    use smallwood_keccak::error::Reject;
    use smallwood_keccak::tx_ref::kat_tx;
    use smallwood_keccak::verify_tx;
    let (public, _) = kat_tx();
    let junk = [0u8; 64];
    for phi in PHIS {
        let ps = ParamSet::best_tx(phi, 512).unwrap();
        let r = verify_tx(&ps, &public, &junk);
        if matches!(phi, 3 | 4) {
            assert!(!matches!(r, Err(Reject::Params(_))), "phi {phi}: {r:?}");
        } else {
            assert_eq!(r, Err(Reject::Params(ParamError::NotCanonical)), "phi {phi}");
        }
    }
}
