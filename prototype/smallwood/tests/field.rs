use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use smallwood::field::*;
use std::collections::HashSet;

const P: u32 = 2_130_706_433;

fn f(x: u32) -> F {
    F::from_u32(x)
}

fn rand_k<K: Ext>(rng: &mut StdRng) -> K {
    let c: Vec<F> = (0..K::ETA).map(|_| f(rng.next_u32() % P)).collect();
    K::from_coords(&c)
}

#[test]
fn defining_polynomials() {
    let x = K5::from_coords(&[f(0), f(1), f(0), f(0), f(0)]);
    assert_eq!(x.exp_u64(5) + x.exp_u64(2) - K5::ONE, K5::ZERO);
    let y = K4::from_coords(&[f(0), f(1), f(0), f(0)]);
    assert_eq!(y.exp_u64(4), K4::from_u32(3));
    assert_eq!(K5::ETA, 5);
    assert_eq!(K4::ETA, 4);
}

#[test]
fn points() {
    assert_eq!(two_adic(10).as_canonical_u32(), 0x334d48c7);
    assert_eq!(two_adic(12).as_canonical_u32(), 0x768fc6fa);
    assert_eq!(two_adic(14).as_canonical_u32(), 0x3e687d4d);
    assert_eq!(two_adic(16).as_canonical_u32(), 0x6e2f4d7a);
    assert_eq!(dom_point(12, 1), two_adic(12));
    let dom: HashSet<u32> = (0..1 << 16).map(|i| dom_point(16, i).as_canonical_u32()).collect();
    assert_eq!(dom.len(), 1 << 16);
    for j in 0..1024 {
        assert!(!dom.contains(&coset_point(j).as_canonical_u32()));
    }
    assert_eq!(coset_point(0), f(3));
}

#[test]
fn deserialize_rejects() {
    let b = |v: u32| v.to_le_bytes();
    assert!(de_f(&b(P)).is_none());
    assert!(de_f(&b(P + 1)).is_none());
    assert!(de_f(&b(0xffff_ffff)).is_none());
    assert_eq!(de_f(&b(P - 1)), Some(f(P - 1)));
    assert!(de_f(&[0, 0, 0]).is_none());
    assert!(de_f(&[0, 0, 0, 0, 0]).is_none());
    assert!(de_k::<K5>(&[0u8; 19]).is_none());
    assert!(de_k::<K4>(&[0u8; 20]).is_none());
    let mut bad = vec![0u8; 16];
    bad[12..].copy_from_slice(&b(P));
    assert!(de_k::<K4>(&bad).is_none());
}

fn roundtrip<K: Ext + std::fmt::Debug>(rng: &mut StdRng) {
    for _ in 0..100 {
        let x = rand_k::<K>(rng);
        let mut v = Vec::new();
        ser_k(&x, &mut v);
        assert_eq!(v.len(), 4 * K::ETA);
        assert_eq!(de_k::<K>(&v), Some(x));
    }
}

#[test]
fn ser_roundtrip() {
    let mut rng = StdRng::seed_from_u64(1);
    roundtrip::<K5>(&mut rng);
    roundtrip::<K4>(&mut rng);
}

fn lagrange_checks<K: Ext + std::fmt::Debug>(rng: &mut StdRng) {
    let xs: Vec<F> = (1..=4).map(f).collect();
    let l = lagrange_at(&xs, K::from_u32(2));
    assert_eq!(l, vec![K::ZERO, K::ONE, K::ZERO, K::ZERO]);
    let xs: Vec<F> = (0..4).map(|_| f(rng.next_u32() % P)).collect();
    let c: Vec<F> = (0..4).map(|_| f(rng.next_u32() % P)).collect();
    let eval = |z: K| c.iter().rev().fold(K::ZERO, |a, ci| a * z + K::from(*ci));
    let z = rand_k::<K>(rng);
    let l = lagrange_at(&xs, z);
    let sum = l.iter().zip(&xs).fold(K::ZERO, |a, (li, x)| a + *li * eval(K::from(*x)));
    assert_eq!(sum, eval(z));
}

#[test]
fn lagrange() {
    let mut rng = StdRng::seed_from_u64(2);
    lagrange_checks::<K5>(&mut rng);
    lagrange_checks::<K4>(&mut rng);
    lagrange_checks::<F>(&mut rng);
}

fn kat(name: &str) -> &'static str {
    include_str!("kat.txt")
        .lines()
        .find_map(|l| l.strip_prefix(name)?.strip_prefix(' '))
        .unwrap_or_else(|| panic!("no kat {name}"))
}

fn coords(s: &str) -> Vec<F> {
    s.split(',').map(|x| f(x.parse().unwrap())).collect()
}

fn hexs(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

#[test]
fn kat_python() {
    let mut v = Vec::new();
    ser_f(f(0x12345678), &mut v);
    assert_eq!(hexs(&v), kat("ser_f.0x12345678"));
    let a5 = K5::from_coords(&coords(kat("k5.a")));
    let b5 = K5::from_coords(&coords(kat("k5.b")));
    assert_eq!(a5 * b5, K5::from_coords(&coords(kat("k5.a*b"))));
    assert_eq!(a5.inverse(), K5::from_coords(&coords(kat("k5.inv(a)"))));
    let a4 = K4::from_coords(&coords(kat("k4.a")));
    let b4 = K4::from_coords(&coords(kat("k4.b")));
    assert_eq!(a4 * b4, K4::from_coords(&coords(kat("k4.a*b"))));
    assert_eq!(a4.inverse(), K4::from_coords(&coords(kat("k4.inv(a)"))));
    let mut v = Vec::new();
    ser_k(&a5, &mut v);
    assert_eq!(hexs(&v), kat("ser_k5.1..5"));
    let mut v = Vec::new();
    ser_k(&a4, &mut v);
    assert_eq!(hexs(&v), kat("ser_k4.1..4"));
    for (k, n) in [(10, "g10"), (12, "g12"), (14, "g14"), (16, "g16")] {
        let want = u32::from_str_radix(kat(n).trim_start_matches("0x"), 16).unwrap();
        assert_eq!(two_adic(k).as_canonical_u32(), want);
    }
    assert_eq!(dom_point(12, 1).as_canonical_u32(), 0x768fc6fa);
    assert_eq!(coset_point(1).as_canonical_u32().to_string(), kat("c1"));
    assert_eq!(coset_point(86).as_canonical_u32().to_string(), kat("c86"));
}
