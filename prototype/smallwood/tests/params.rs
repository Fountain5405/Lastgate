use smallwood::*;
use Lambda::{L100, L128};

fn close(a: f64, b: f64, tol: f64) -> bool {
    (a - b).abs() <= tol
}

#[test]
fn headline_128() {
    let p = Params::new(L128, 4096, 61).unwrap();
    assert_eq!((p.s_prime, p.eta_decs, p.n, p.vec_len), (26, 24, 248, 15_080));
    assert_eq!((p.d_p(), p.d_q(), p.fixed_len(), p.a_mt_worst()), (86, 147, 39_944, 188));
    assert!(close(p.a_mt_expected(), 168.0, 0.05));
    assert!(close(p.opening_bits(), 128.09, 0.01));
    assert!(close(p.decs_bits(), 135.1, 0.1));
}

#[test]
fn headline_100() {
    let p = Params::new(L100, 4096, 70).unwrap();
    assert_eq!((p.s_prime, p.eta_decs, p.n, p.vec_len), (21, 24, 215, 15_014));
    assert_eq!((p.fixed_len(), p.a_mt_worst()), (31_423, 158));
    assert!(close(p.a_mt_expected(), 142.2, 0.05));
    assert!(close(p.opening_bits(), 100.15, 0.01));
    assert!(close(p.decs_bits(), 113.2, 0.1));
}

#[test]
fn best_table() {
    // (lambda, N, s, s', eta_decs, n, bytes worst)
    let rows = [
        (L128, 1024, 67, 48, 21, 226, 67_420),
        (L128, 4096, 61, 26, 24, 248, 45_960),
        (L128, 16384, 54, 18, 26, 280, 38_192),
        (L128, 65536, 53, 14, 29, 285, 33_740),
        (L100, 1024, 68, 37, 19, 221, 50_602),
        (L100, 4096, 70, 21, 24, 215, 35_373),
        (L100, 16384, 54, 14, 24, 279, 29_390),
        (L100, 65536, 55, 11, 28, 273, 26_366),
    ];
    for (l, nl, s, sp, ed, n, bytes) in rows {
        let p = Params::best(l, nl);
        assert_eq!((p.s, p.s_prime, p.eta_decs, p.n), (s, sp, ed, n), "{l:?} {nl}");
        assert_eq!(p.proof_len(p.a_mt_worst()), bytes, "{l:?} {nl}");
    }
}

#[test]
fn invalid_sets() {
    assert!(Params::new(L128, 4096, 600).is_err());
    assert!(Params::new(L128, 1000, 61).is_err());
    assert!(Params::new(L128, 512, 61).is_err());
    assert!(Params::new(L128, 131_072, 61).is_err());
    assert!(Params::new(L128, 4096, 0).is_err());
    assert!(Params::custom(L128, 8, 4, 2, 4, 100).is_err());
    assert!(Params::custom(L128, 131_072, 4, 2, 4, 100).is_err());
    assert!(Params::custom(L128, 1000, 4, 2, 4, 100).is_err());
    assert!(Params::custom(L128, 16, 4, 2, 4, 100).is_ok());
}

#[test]
fn custom_toy() {
    let p = Params::custom(L128, 1024, 32, 2, 12, 15_080).unwrap();
    assert_eq!((p.d_p(), p.d_q(), p.n), (33, 65, 472));
}

#[test]
fn validate_accepts_constructed_sets() {
    for l in [L128, L100] {
        Params::new(l, 4096, 61).unwrap().validate().unwrap();
        Params::best(l, 1024).validate().unwrap();
        Params::custom(l, 256, 8, 4, 6, 100).unwrap().validate().unwrap();
    }
    let mut p = Params::custom(L128, 256, 8, 4, 6, 100).unwrap();
    p.n += 1;
    assert!(p.validate().is_err());
}

#[test]
fn custom_huge_values_do_not_overflow() {
    assert!(Params::custom(L128, 256, 8, usize::MAX, 6, 100).is_err());
    assert!(Params::custom(L128, 256, 8, usize::MAX - 5, 6, 100).is_err());
    assert!(Params::custom(L128, 256, 512, usize::MAX, 6, 100).is_err());
}

#[test]
fn caps_on_eta_decs_and_vec_len() {
    assert!(Params::custom(L128, 256, 8, 4, MAX_ETA_DECS, 100).is_ok());
    assert_eq!(Params::custom(L128, 256, 8, 4, MAX_ETA_DECS + 1, 100), Err(ParamError::EtaDecsTooLarge));
    assert!(Params::custom(L128, 256, 8, 4, 6, MAX_VEC_LEN).is_ok());
    assert_eq!(Params::custom(L128, 256, 8, 4, 6, MAX_VEC_LEN + 1), Err(ParamError::VecLenTooLarge));
    // hand-built sets
    let base = Params::custom(L128, 256, 8, 4, 6, 100).unwrap();
    let mut p = base.clone();
    p.eta_decs = usize::MAX;
    assert_eq!(p.validate(), Err(ParamError::EtaDecsTooLarge));
    let mut p = base.clone();
    p.vec_len = usize::MAX;
    p.n = p.vec_len.div_ceil(p.s);
    assert_eq!(p.validate(), Err(ParamError::VecLenTooLarge));
    // the lengths saturate instead of wrapping, whatever the set
    let mut p = base;
    (p.eta_decs, p.s_prime, p.n) = (usize::MAX, usize::MAX, usize::MAX);
    assert_eq!(p.fixed_len(), usize::MAX);
    assert_eq!(p.proof_len(usize::MAX), usize::MAX);
    // real sets stay far below the caps
    for l in [L128, L100] {
        for s in [1, 100, 512] {
            if let Ok(p) = Params::new(l, 65_536, s) {
                p.validate().unwrap();
                assert!(p.eta_decs < MAX_ETA_DECS / 8, "{} for s {s}", p.eta_decs);
            }
        }
    }
}
