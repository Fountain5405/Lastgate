use num_bigint::BigUint;
use smallwood_keccak::field::*;
use std::sync::OnceLock;

mod common;
use common::Rng;

/// Product of two monomials (as bit sets of variables X_0..X_6), reduced by X_k^2 = X_{k-1} X_k + 1.
fn mono_mul(i: usize, j: usize) -> u128 {
    if i & j == 0 {
        return 1u128 << (i | j);
    }
    let v = 7 - ((i & j) as u8).leading_zeros() as usize;
    let bit = 1usize << v;
    let (i2, j2) = (i & !bit, j & !bit);
    let p = mono_mul(i2, j2);
    let mut out = p; // the "+ 1" term
    let extra = if v == 0 { bit } else { bit | (1 << (v - 1)) };
    for q in 0..128usize {
        if p >> q & 1 == 1 {
            out ^= if v == 0 { 1u128 << (q | extra) } else { mono_mul(q, extra) };
        }
    }
    out
}

fn mono_table() -> &'static Vec<u128> {
    static T: OnceLock<Vec<u128>> = OnceLock::new();
    T.get_or_init(|| (0..128 * 128).map(|n| mono_mul(n / 128, n % 128)).collect())
}

fn slow_mul(a: u128, b: u128) -> u128 {
    let t = mono_table();
    let mut r = 0u128;
    for i in 0..128 {
        if a >> i & 1 == 1 {
            for j in 0..128 {
                if b >> j & 1 == 1 {
                    r ^= t[i * 128 + j];
                }
            }
        }
    }
    r
}

#[test]
fn binius_t4() {
    for (a, b, c) in [(0x48a8u16, 0xf8a4u16, 0x3656u16), (0xf8a4, 0xf8a4, 0xe7e6), (0x448b, 0x0585, 0x47d3), (0x0585, 0x0585, 0x8057), (0x0001, 0x6a57, 0x6a57),
        (0xf62c, 0x0dbd, 0xa9da), (0xf62c, 0xf62c, 0x37bb)] {
        assert_eq!(I(a) * I(b), I(c));
        assert_eq!(K(a.into()) * K(b.into()), K(c.into()));
        assert_eq!(mul_tower(4, a.into(), b.into()), u128::from(c));
    }
}

#[test]
fn binius_t3() {
    for (a, b, c) in [(0x1bu8, 0xa8u8, 0x09u8), (0x76, 0x51, 0x84), (0xe4, 0x8f, 0x0e), (0x42, 0x66, 0xea), (0x68, 0xd0, 0xc5)] {
        assert_eq!(mul_tower(3, a.into(), b.into()), u128::from(c));
        assert_eq!(K(a.into()) * K(b.into()), K(c.into()));
    }
}

#[test]
fn binius_t6() {
    for (a, b, c) in [(0xc84d619110831cefu64, 0xa14fu64, 0x3565086d6b9ef595u64), (0xa14f580107030300, 0xf404, 0x83e7239eb819a6ac),
        (0xf404210706070403, 0x6b44, 0x790541c54ffa2ede), (0x6b44000404006b44, 0x13, 0x7018004c4c007018),
        (0x6b44000404006b44, 0x6b44000404006b44, 0xc59751e6f1769000), (0xeb, 0xfba1, 0x7689)] {
        assert_eq!(mul_tower(6, a.into(), b.into()), u128::from(c));
        assert_eq!(K(a.into()) * K(b.into()), K(c.into()));
    }
}

#[test]
fn defining_relations() {
    assert_eq!(K(2) * K(2), K(3));
    assert_eq!(K(4) * K(4), K(9));
    for k in 1..=6u32 {
        assert_eq!(K(1 << (1 << k)) * K(1 << (1 << k)), K((1 << ((1 << k) + (1 << (k - 1)))) | 1));
    }
}

#[test]
fn two_implementations() {
    let mut r = Rng(1);
    for _ in 0..10_000 {
        let (a, b) = (r.k(), r.k());
        let c = (a * b).0;
        assert_eq!(c, mul_tower(7, a.0, b.0));
        assert_eq!(c, slow_mul(a.0, b.0));
    }
    for _ in 0..100_000 {
        let (a, b) = (r.i(), r.i());
        assert_eq!((a * b).0 as u128, mul_tower(4, a.0.into(), b.0.into()));
    }
}

#[test]
#[ignore = "lab: 10^6 slow reference products (C.1 (i))"]
fn two_implementations_1e6() {
    let mut r = Rng(2);
    for _ in 0..1_000_000 {
        let (a, b) = (r.k(), r.k());
        assert_eq!((a * b).0, slow_mul(a.0, b.0));
        assert_eq!((a * b).0, mul_tower(7, a.0, b.0));
    }
}

#[test]
fn axioms_and_inverses() {
    let mut r = Rng(3);
    for _ in 0..1000 {
        let (a, b, c) = (r.k(), r.k(), r.k());
        assert_eq!((a * b) * c, a * (b * c));
        assert_eq!(a * b, b * a);
        assert_eq!(a * (b + c), a * b + a * c);
        assert_eq!(a * K::ONE, a);
        let mut s = a;
        for _ in 0..128 {
            s = s * s;
        }
        assert_eq!(s, a);
        if a != K::ZERO {
            assert_eq!(a * a.inv().unwrap(), K::ONE);
        }
        let (a, b, c) = (r.i(), r.i(), r.i());
        assert_eq!((a * b) * c, a * (b * c));
        assert_eq!(a * b, b * a);
        assert_eq!(a * (b + c), a * b + a * c);
        assert_eq!(a * I::ONE, a);
        let mut s = a;
        for _ in 0..16 {
            s = s * s;
        }
        assert_eq!(s, a);
        if a != I::ZERO {
            assert_eq!(a * a.inv().unwrap(), I::ONE);
        }
    }
    assert_eq!(K::ZERO.inv(), None);
    assert_eq!(I::ZERO.inv(), None);
}

#[test]
fn generators() {
    let ps: [u128; 9] = [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721];
    let prod = ps.iter().fold(BigUint::from(1u32), |acc, &p| acc * p);
    assert_eq!(prod, (BigUint::from(1u32) << 128) - 1u32);
    let g = K(0x2E895399AF449ACE499596F6E5FCCAFA);
    for p in ps {
        assert_ne!(g.pow(u128::MAX / p), K::ONE, "p = {p}");
    }
    for p in [3u128, 5, 17, 257] {
        assert_ne!(I(0xE2DE).pow(65535 / p), I::ONE, "p = {p}");
    }
}

#[test]
fn subfield_coords() {
    let mut r = Rng(4);
    for _ in 0..1000 {
        let (k, c) = (r.k(), r.i());
        assert_eq!(k.mul_i(c), k * K::from_i(c));
        for a in 0..8 {
            assert_eq!(K::from_i(c) * K(1 << (16 * a)), K(u128::from(c.0) << (16 * a)));
            assert_eq!(k.coord(a), I((k.0 >> (16 * a)) as u16));
        }
        let cs: [I; 8] = std::array::from_fn(|_| r.i());
        let kk = K::from_coords(cs);
        for a in 0..8 {
            assert_eq!(kk.coord(a), cs[a]);
        }
        assert_eq!(K::from_coords(std::array::from_fn(|a| k.coord(a))), k);
        for u in [0usize, 1, 15, 16, 77, 127] {
            assert_eq!(k.bit(u), k.0 >> u & 1 == 1);
        }
    }
}

#[test]
fn serialization() {
    let mut v = Vec::new();
    ser_i(I(0x1234), &mut v);
    assert_eq!(v, [0x34, 0x12]);
    let mut v = Vec::new();
    ser_k(K(0x0102), &mut v);
    assert_eq!(v.len(), 16);
    assert_eq!(v[..2], [0x02, 0x01]);
    assert!(v[2..].iter().all(|&b| b == 0));
    let mut v = Vec::new();
    ser_k(K(1 << 120), &mut v);
    assert_eq!(v[15], 1);
    assert_eq!(de_k(&[0; 15]), None);
    assert_eq!(de_k(&[0; 17]), None);
    assert_eq!(de_i(&[0; 3]), None);
    assert_eq!(de_i(&[0; 1]), None);
    let mut r = Rng(5);
    for _ in 0..100 {
        let (i, k) = (r.i(), r.k());
        let (mut a, mut b) = (Vec::new(), Vec::new());
        ser_i(i, &mut a);
        ser_k(k, &mut b);
        assert_eq!(de_i(&a), Some(i));
        assert_eq!(de_k(&b), Some(k));
    }
}

#[test]
fn eq_and_lagrange() {
    let mut r = Rng(6);
    for _ in 0..100 {
        let n = 1 + (r.u64() % 6) as usize;
        let a: Vec<K> = (0..n).map(|_| r.k()).collect();
        let b: Vec<K> = (0..n).map(|_| r.k()).collect();
        let want = a.iter().zip(&b).fold(K::ONE, |acc, (&x, &y)| acc * (x * y + (K::ONE + x) * (K::ONE + y)));
        assert_eq!(eq_eval(&a, &b), want);
    }
    for n in 0..=6 {
        let a: Vec<K> = (0..n).map(|_| r.k()).collect();
        let t = eq_table(&a);
        assert_eq!(t.len(), 1 << n);
        let mut sum = K::ZERO;
        for x in 0..1usize << n {
            let bits: Vec<K> = (0..n).map(|i| K((x >> i & 1) as u128)).collect();
            assert_eq!(t[x], eq_eval(&a, &bits));
            sum += t[x];
        }
        assert_eq!(sum, K::ONE);
    }
    let xs = [K(0), K(1), K(2), K(3)];
    for j in 0..4u128 {
        let l = lagrange_at(&xs, K(j));
        for (i, &v) in l.iter().enumerate() {
            assert_eq!(v, if i as u128 == j { K::ONE } else { K::ZERO });
        }
    }
    let c: [K; 4] = std::array::from_fn(|_| r.k());
    let f = |x: K| c[0] + c[1] * x + c[2] * x * x + c[3] * x * x * x;
    let z = r.k();
    let l = lagrange_at(&xs, z);
    let got = xs.iter().zip(&l).fold(K::ZERO, |acc, (&x, &li)| acc + li * f(x));
    assert_eq!(got, f(z));
}

#[test]
fn rank() {
    assert_eq!(rank_f2(&[K(1), K(2), K(3)]), 2);
    let all: Vec<K> = (0..128).map(|u| K(1u128 << u)).collect();
    assert_eq!(rank_f2(&all), 128);
    assert_eq!(rank_f2(&[]), 0);
}

#[test]
fn python_products() {
    let text = include_str!("kat.txt");
    let mut n = 0;
    for line in text.lines().filter(|l| l.starts_with("kmul.")) {
        let f: Vec<&str> = line.split(' ').collect();
        let h = |s: &str| u128::from_str_radix(s, 16).unwrap();
        assert_eq!((K(h(f[1])) * K(h(f[2]))).0, h(f[3]), "{}", f[0]);
        n += 1;
    }
    assert_eq!(n, 8);
}

#[test]
fn shared_helpers() {
    use rand::rngs::StdRng;
    use rand::{Rng as _, SeedableRng};
    assert_eq!(bit_table(&[true, false]), [K::ONE, K::ZERO]);
    let (mut a, mut b) = (StdRng::seed_from_u64(9), StdRng::seed_from_u64(9));
    let mut buf = [0u8; 6];
    b.fill_bytes(&mut buf);
    let want: Vec<I> = buf.chunks(2).map(|c| I(u16::from_le_bytes([c[0], c[1]]))).collect();
    assert_eq!(rand_i_vec(&mut a, 3), want);
    let (mut a, mut b) = (StdRng::seed_from_u64(9), StdRng::seed_from_u64(9));
    let mut two = [0u8; 2];
    b.fill_bytes(&mut two);
    assert_eq!(rand_i(&mut a), I(u16::from_le_bytes(two)));
}
