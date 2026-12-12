mod common;
use common::{Rng, honest_run, kat, mle};
use smallwood_keccak::error::Reject;
use smallwood_keccak::field::*;
use smallwood_keccak::merge::*;
use smallwood_keccak::params::{Shape, Variant};
use smallwood_keccak::sumcheck::TraceAlloc;
use smallwood_keccak::transcript::{Transcript, label};

const VARIANTS: [Variant; 2] = [Variant::ZFree, Variant::ZCommitted];
const SHAPES: [(usize, usize); 2] = [(3, 3), (1, 12)];

/// `len` accepted tail challenges, by rejection from `rng`.
fn accepted_seq(rng: &mut Rng, len: usize) -> Vec<K> {
    let mut r = Vec::new();
    while r.len() < len {
        let c = rng.k();
        if tail_accepts(&r, c) {
            r.push(c);
        }
    }
    r
}

/// Rank over F of chi_x(r), x < 128 (or fewer vectors if r is short).
fn rank128(r: &[K]) -> usize {
    rank_f2(&chi_vectors(r)[..128.min(1 << r.len())])
}

#[test]
fn chi_matches_product() {
    let mut rng = Rng(1);
    for i in 1..=6 {
        let r: Vec<K> = (0..i).map(|_| rng.k()).collect();
        let chi = chi_vectors(&r);
        assert_eq!(chi.len(), 1 << i);
        for (x, c) in chi.iter().enumerate() {
            let want = (0..i).fold(K::ONE, |a, j| {
                let xj = if x >> j & 1 == 1 { K::ONE } else { K::ZERO };
                a * (xj * r[j] + (K::ONE + xj) * (K::ONE + r[j]))
            });
            assert_eq!(*c, want, "i={i} x={x}");
        }
    }
}

#[test]
fn crafted_vectors_c6() {
    let mut rng = Rng(2);
    for r1 in [K::ZERO, K::ONE] {
        assert!(!tail_accepts(&[], r1));
        assert!(rank_f2(&chi_vectors(&[r1])) < 2);
    }
    let r1 = accepted_seq(&mut rng, 1)[0];
    assert!(!tail_accepts(&[r1], r1));
    assert!(rank_f2(&chi_vectors(&[r1, r1])) < 4);
    let p6 = accepted_seq(&mut rng, 6);
    for &rj in &p6 {
        let r: Vec<K> = p6.iter().copied().chain([rj]).collect();
        assert!(!tail_accepts(&p6, rj));
        assert!(rank128(&r) < 128);
    }
    for i in [8, 11] {
        let p = accepted_seq(&mut rng, i - 1);
        let r: Vec<K> = p.iter().copied().chain([K::ONE]).collect();
        assert!(!tail_accepts(&p, K::ONE));
        assert_eq!(rank128(&r), 0);
    }
}

#[test]
fn accepted_point_hiding() {
    let mut rng = Rng(3);
    for len in [11, 15] {
        for _ in 0..20 {
            assert_eq!(rank128(&accepted_seq(&mut rng, len)), 128);
        }
    }
}

#[test]
fn counter_routine_8_5a() {
    let tr = Transcript::from_state_TEST_ONLY(Variant::ZFree, [7; 32]);
    let mut rng = Rng(4);
    for len in [0, 6] {
        let prefix = accepted_seq(&mut rng, len);
        let (c, r) = find_counter(&tr, &prefix).unwrap();
        assert_eq!(check_counter(&tr, &prefix, c), Ok(r));
        let acc = |k: u8| tail_accepts(&prefix, tr.chalc(k).k());
        // a larger accepted counter is not the smallest
        let bigger = (c + 1..=255).find(|&k| acc(k)).unwrap();
        assert_eq!(check_counter(&tr, &prefix, bigger), Err(Reject::Counter));
        // every smaller counter has a rejected candidate
        assert!(len == 0 || c > 0);
        for k in 0..c {
            assert!(!acc(k));
            assert_eq!(check_counter(&tr, &prefix, k), Err(Reject::Counter));
        }
    }
}

#[allow(dead_code)]
fn _t(m: MergeMsgs) {
    let _: &Vec<u8> = &m.ctrs;
}

#[test]
fn counter_kat() {
    let mut tr = Transcript::init(&common::p1(), &common::kat_public());
    tr.absorb(label::ROOT, &[0x11; 32]);
    let (mut prefix, mut ctrs) = (Vec::new(), Vec::new());
    for i in 1..=8u8 {
        tr.absorb(label::MG, &[i; 32]);
        let (c, r) = find_counter(&tr, &prefix).unwrap();
        prefix.push(r);
        ctrs.push(c.to_string());
        tr.absorb(label::MG_CTR, &[c]);
    }
    assert_eq!(ctrs.join(" "), kat("tail.ctr"));
    assert_eq!(format!("{:x}", prefix[6].0), kat("tail.r7"));
}

#[test]
fn a_tilde_c4() {
    let mut rng = Rng(5);
    for v in VARIANTS {
        let sh = Shape::new(v, 3, 3);
        let maps = smallwood_keccak::layout::affine_maps(&sh);
        let (ls, lw) = (sh.l_slots() as usize, sh.l_w as usize);
        for _ in 0..100 {
            let ks = |rng: &mut Rng, n: usize| (0..n).map(|_| rng.k()).collect::<Vec<K>>();
            let pts = smallwood_keccak::layer::Points { rho_d: ks(&mut rng, ls), rho_0: ks(&mut rng, ls), lam_0: rng.k() };
            let gamma = [rng.k(), rng.k()];
            let rho_w = ks(&mut rng, lw);
            let table = a_table(&sh, &maps, gamma, &pts);
            assert_eq!(table.len(), 1 << lw);
            let e = eq_table(&rho_w);
            let want = table.iter().zip(&e).fold(K::ZERO, |a, (&x, &y)| a + x * y);
            assert_eq!(a_tilde(&sh, &maps, gamma, &pts, &rho_w), want);
            assert!(table[..2048].iter().all(|&x| x == K::ZERO));
            assert!(table[2048 + sh.omega_f..].iter().all(|&x| x == K::ZERO));
        }
    }
}

#[test]
fn completeness() {
    for v in VARIANTS {
        for (n, phi) in SHAPES {
            let run = honest_run(v, n, phi, 11 + n as u64);
            let (mut tp, mut ap) = (run.tr_p.clone(), run.alloc_p.clone());
            let (msgs, rho_w) = merge_prove(&mut tp, &run.sh, &run.maps, &run.pts, &run.w_star, &run.t, &mut ap, &MergeOpts::default()).unwrap();
            let (mut tv, mut av) = (run.tr_v.clone(), run.alloc_v.clone());
            let out = merge_verify(&mut tv, &run.sh, &run.public, &run.maps, &run.lay, &msgs, &mut av, &MergeOpts::default()).unwrap();
            assert_eq!(tp.state(), tv.state());
            assert_eq!((ap.used(), av.used()), (run.alloc_p.used() + 2 * run.sh.l_w as usize, run.alloc_v.used() + 2 * run.sh.l_w as usize));
            assert_eq!(out.rho_w, rho_w);
            assert_eq!(out.rho_w.len(), 4 + run.sh.l_star as usize);
            assert_eq!(msgs.ctrs.len(), run.sh.l_star as usize);
            assert_eq!(msgs.rounds.len(), run.sh.l_w as usize);
            assert_eq!(out.chat3.eval(&run.t), out.a_tilde * mle(&run.w_star, &out.rho_w), "{v:?} n={n}");
            assert_eq!(rank128(&out.rho_w[4..]), 128);
        }
    }
}

#[test]
fn mg_ctr_absorbed() {
    let run = honest_run(Variant::ZFree, 3, 3, 21);
    let bad = MergeOpts { skip_mg_ctr: true, ..Default::default() };
    let mut tp = run.tr_p.clone();
    let (msgs, _) = merge_prove(&mut tp, &run.sh, &run.maps, &run.pts, &run.w_star, &run.t, &mut run.alloc_p.clone(), &bad).unwrap();
    let mut tv = run.tr_v.clone();
    let out = merge_verify(&mut tv, &run.sh, &run.public, &run.maps, &run.lay, &msgs, &mut run.alloc_v.clone(), &MergeOpts::default());
    assert!(out.is_err_and(|e| e == Reject::Counter) || tp.state() != tv.state());
}

#[test]
fn second_accepted_counter_rejected() {
    let run = honest_run(Variant::ZFree, 3, 3, 22);
    for i in [1, 7, 10] {
        let opts = MergeOpts { second_accepted_in: Some(i), ..Default::default() };
        let (msgs, _) = merge_prove(&mut run.tr_p.clone(), &run.sh, &run.maps, &run.pts, &run.w_star, &run.t, &mut TraceAlloc::default(), &opts).unwrap();
        let out = merge_verify(&mut run.tr_v.clone(), &run.sh, &run.public, &run.maps, &run.lay, &msgs, &mut TraceAlloc::default(), &MergeOpts::default());
        assert_eq!(out.err(), Some(Reject::Counter), "tail round {i}");
    }
}

#[test]
fn reject_all_restarts() {
    let run = honest_run(Variant::ZFree, 3, 3, 23);
    let opts = MergeOpts { reject_all: true, ..Default::default() };
    let r = merge_prove(&mut run.tr_p.clone(), &run.sh, &run.maps, &run.pts, &run.w_star, &run.t, &mut TraceAlloc::default(), &opts);
    assert!(r.is_err());
}
