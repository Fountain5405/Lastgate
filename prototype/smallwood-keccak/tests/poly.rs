mod common;

use common::Rng;
use smallwood_keccak::field::{I, K};
use smallwood_keccak::poly::*;
use std::collections::BTreeSet;

/// k distinct points of I.
fn points(rng: &mut Rng, k: usize) -> Vec<I> {
    let mut s = BTreeSet::new();
    while s.len() < k {
        s.insert(rng.i().0);
    }
    s.into_iter().map(I).collect()
}

/// A polynomial with k coefficients and a nonzero leading one.
fn poly(rng: &mut Rng, k: usize) -> Vec<K> {
    let mut a: Vec<K> = (0..k).map(|_| rng.k()).collect();
    a[k - 1] = K(rng.u128() | 1);
    a
}

#[test]
fn interpolate_eval() {
    let mut rng = Rng(11);
    for _ in 0..100 {
        let xs = points(&mut rng, 48);
        let yi: Vec<I> = (0..48).map(|_| rng.i()).collect();
        let yk: Vec<K> = (0..48).map(|_| rng.k()).collect();
        let (ci, ck) = (interpolate(&xs, &yi), interpolate(&xs, &yk));
        assert_eq!((ci.len(), ck.len()), (48, 48));
        for (j, &x) in xs.iter().enumerate() {
            assert_eq!(eval(&ci, x), yi[j]);
            assert_eq!(eval(&ck, x), yk[j]);
        }
    }
}

#[test]
fn eval_on_dom_matches() {
    let mut rng = Rng(12);
    for n in [512usize, 2048] {
        let c: Vec<I> = (0..48).map(|_| rng.i()).collect();
        let v = eval_on_dom(&c, n);
        assert_eq!(v.len(), n);
        for (j, &y) in v.iter().enumerate() {
            assert_eq!(y, eval(&c, dom_point(j)));
        }
    }
}

#[test]
fn points_are_elem() {
    for j in [0usize, 1, 2, 511, 2047] {
        assert_eq!(dom_point(j), I(j as u16));
        assert_eq!(om_point(2048, j), I(2048 + j as u16));
    }
}

#[test]
fn k_polys() {
    let mut rng = Rng(13);
    for _ in 0..20 {
        let (a, b) = (poly(&mut rng, 20), poly(&mut rng, 7));
        let ab = mul_k(&a, &b);
        assert_eq!(ab.len(), 26);
        assert_eq!(div_exact_k(&ab, &b), Some(a.clone()));
        let (q, r) = div_rem_k(&ab, &b);
        assert_eq!(q, a);
        assert!(r.iter().all(|&x| x == K(0)));
        // a non-multiple: a is not a multiple of b, and q b + r == a
        assert_eq!(div_exact_k(&a, &b), None);
        let (q, r) = div_rem_k(&a, &b);
        assert!(r.iter().any(|&x| x != K(0)));
        let mut back = mul_k(&q, &b);
        for (i, &x) in r.iter().enumerate() {
            back[i] += x;
        }
        assert_eq!(back, a);
    }
    assert_eq!(div_exact_k(&[K(1)], &[]), None);
    let xs: Vec<K> = (1..=13u128).map(K).collect();
    let ys: Vec<K> = (0..13).map(|_| rng.k()).collect();
    let c = interpolate_k(&xs, &ys);
    assert_eq!(c.len(), 13);
    for (x, y) in xs.iter().zip(&ys) {
        assert_eq!(eval_k(&c, *x), *y);
    }
}
