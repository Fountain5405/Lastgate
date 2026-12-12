use num_bigint::BigUint;
use rand::rngs::StdRng;
use rand::{Rng as _, SeedableRng};
use smallwood_keccak::field::*;
use smallwood_keccak::{Ext, K256};
use std::sync::OnceLock;

mod common;
mod d3b;
use common::Rng;
use d3b::rk256;

fn h(s: &str) -> K256 {
    assert_eq!(s.len(), 64);
    K256([u128::from_str_radix(&s[32..], 16).unwrap(), u128::from_str_radix(&s[..32], 16).unwrap()])
}

/// Product of two monomials (bit sets of X_0..X_7) as a 256-bit vector, reduced by X_k^2 = X_{k-1} X_k + 1 alone.
fn mono_mul(memo: &mut Vec<Option<[u128; 2]>>, i: usize, j: usize) -> [u128; 2] {
    if let Some(v) = memo[i * 256 + j] {
        return v;
    }
    let out = if i & j == 0 {
        let m = i | j;
        if m < 128 { [1u128 << m, 0] } else { [0, 1u128 << (m - 128)] }
    } else {
        let v = 7 - ((i & j) as u8).leading_zeros() as usize;
        let bit = 1usize << v;
        let p = mono_mul(memo, i & !bit, j & !bit);
        let extra = if v == 0 { bit } else { bit | (1 << (v - 1)) };
        let mut out = p; // the "+ 1" term
        for q in 0..256usize {
            if p[q / 128] >> (q % 128) & 1 == 1 {
                let t = mono_mul(memo, q, extra);
                out = [out[0] ^ t[0], out[1] ^ t[1]];
            }
        }
        out
    };
    memo[i * 256 + j] = Some(out);
    out
}

fn mono_table() -> &'static Vec<[u128; 2]> {
    static T: OnceLock<Vec<[u128; 2]>> = OnceLock::new();
    T.get_or_init(|| {
        let mut memo = vec![None; 256 * 256];
        (0..256 * 256).map(|n| mono_mul(&mut memo, n / 256, n % 256)).collect()
    })
}

fn slow_mul256(a: [u128; 2], b: [u128; 2]) -> [u128; 2] {
    let t = mono_table();
    let mut r = [0u128; 2];
    for i in 0..256 {
        if a[i / 128] >> (i % 128) & 1 == 1 {
            for j in 0..256 {
                if b[j / 128] >> (j % 128) & 1 == 1 {
                    let m = t[i * 256 + j];
                    r = [r[0] ^ m[0], r[1] ^ m[1]];
                }
            }
        }
    }
    r
}

fn a256() -> K256 {
    h("201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201")
}
fn b256() -> K256 {
    h("403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221")
}

#[test]
fn c1_vectors() {
    let (a, b) = (a256(), b256());
    assert_eq!(a * b, h("1755c5e8ec3b8f684d4705a820cec0292c5ecc96ceb921e2d6f62919ac3e99e8"));
    assert_eq!(a * a, h("f9c914599965b951e7ad71d3c956da4c0f33fb3fb7fc3fc8d954974c974c4cc3"));
    assert_eq!(Ext::inv(a), Some(h("4f8e77dc21e7ba8842cfe415e119b4b34b8201366054524b876d179f4f22c551")));
    assert_eq!(Ext::inv(b), Some(h("1cfb1ee8bdd559d9f1d59228231a579fdc36707180c02f9aeebf4b3ebd3ba73c")));
    let e = <K256 as Ext>::elem(1u128 << 127);
    assert_eq!(e, K256([1u128 << 127, 0]));
    let e255 = K256([0, 1u128 << 127]);
    assert_eq!(e255 * e255, h("474b26c64b63c63a26c6636dc63a6da526c6636dc63a6da5c63a6da56da5a557"));
    let (x, y) = (K(a.0[0]), K(b.0[0]));
    let want = 0x471f3b68e492379c1fde9fc2154ccec3u128;
    assert_eq!(x * y, K(want));
    assert_eq!(K256([x.0, 0]) * K256([y.0, 0]), K256([want, 0]));
    let mut v = Vec::new();
    Ext::ser(a, &mut v);
    let want: Vec<u8> = (1..=32).collect();
    assert_eq!(v, want);
}

#[test]
fn defining_relations() {
    let e = |u: u32| K256(if u < 128 { [1u128 << u, 0] } else { [0, 1u128 << (u - 128)] });
    for k in 1..=7u32 {
        let x = e(1 << k);
        assert_eq!(x * x, e((1 << k) + (1 << (k - 1))) + K256::ONE, "k = {k}");
    }
    assert_eq!(K256([0, 1]) * K256([0, 1]), K256([1, 1u128 << 64]));
}

#[test]
fn d3a_subfield_vectors() {
    let e = |x: u128| K256([x, 0]);
    for (a, b, c) in [(0x48a8u128, 0xf8a4u128, 0x3656u128), (0xf8a4, 0xf8a4, 0xe7e6), (0x448b, 0x0585, 0x47d3), (0x0585, 0x0585, 0x8057), (0x0001, 0x6a57, 0x6a57),
        (0xf62c, 0x0dbd, 0xa9da), (0xf62c, 0xf62c, 0x37bb)] {
        assert_eq!(e(a) * e(b), e(c));
    }
    for (a, b, c) in [(0x1bu128, 0xa8u128, 0x09u128), (0x76, 0x51, 0x84), (0xe4, 0x8f, 0x0e), (0x42, 0x66, 0xea), (0x68, 0xd0, 0xc5)] {
        assert_eq!(e(a) * e(b), e(c));
    }
    for (a, b, c) in [(0xc84d619110831cefu128, 0xa14fu128, 0x3565086d6b9ef595u128), (0xa14f580107030300, 0xf404, 0x83e7239eb819a6ac),
        (0xf404210706070403, 0x6b44, 0x790541c54ffa2ede), (0x6b44000404006b44, 0x13, 0x7018004c4c007018),
        (0x6b44000404006b44, 0x6b44000404006b44, 0xc59751e6f1769000), (0xeb, 0xfba1, 0x7689)] {
        assert_eq!(e(a) * e(b), e(c));
    }
}

#[test]
fn two_implementations() {
    let mut r = Rng(11);
    for _ in 0..10_000 {
        let (a, b) = (rk256(&mut r), rk256(&mut r));
        let c = (a * b).0;
        assert_eq!(c, mul_tower8(a.0, b.0));
        assert_eq!(c, slow_mul256(a.0, b.0));
    }
    for _ in 0..300 {
        let (x, y) = (r.k(), r.k());
        assert_eq!(K256::from_k(x) * K256::from_k(y), K256::from_k(x * y));
    }
}

#[test]
#[ignore = "lab: 10^6 slow reference products (C.1, B.2)"]
fn two_implementations256_1e6() {
    let mut r = Rng(12);
    for _ in 0..1_000_000 {
        let (a, b) = (rk256(&mut r), rk256(&mut r));
        assert_eq!((a * b).0, slow_mul256(a.0, b.0));
        assert_eq!((a * b).0, mul_tower8(a.0, b.0));
    }
}

#[test]
fn axioms_and_inverses() {
    let mut r = Rng(13);
    for _ in 0..1000 {
        let (a, b, c) = (rk256(&mut r), rk256(&mut r), rk256(&mut r));
        assert_eq!((a * b) * c, a * (b * c));
        assert_eq!(a * b, b * a);
        assert_eq!(a * (b + c), a * b + a * c);
        assert_eq!(a * K256::ONE, a);
        let mut s = a;
        for _ in 0..256 {
            s = s * s;
        }
        assert_eq!(s, a);
        if a != K256::ZERO {
            assert_eq!(a * Ext::inv(a).unwrap(), K256::ONE);
        }
    }
    assert_eq!(Ext::inv(K256::ZERO), None);
}

fn exp(n: &BigUint) -> [u128; 2] {
    let d = n.to_u64_digits();
    let w = |i: usize| d.get(i).copied().unwrap_or(0) as u128;
    [w(0) | w(1) << 64, w(2) | w(3) << 64]
}

#[test]
fn generator() {
    let ps: [u128; 11] = [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721, 59649589127497217, 5704689200685129054721];
    let prod = ps.iter().fold(BigUint::from(1u32), |acc, &p| acc * p);
    let full = (BigUint::from(1u32) << 256) - 1u32;
    assert_eq!(prod, full);
    let g = K256([8, 1]);
    for p in ps {
        assert_ne!(g.pow(exp(&(&full / p))), K256::ONE, "p = {p}");
    }
    for j in 0..8u128 {
        let x = K256([j, 1]);
        assert!(ps.iter().any(|&p| x.pow(exp(&(&full / p))) == K256::ONE), "j = {j}");
    }
    let mut r = Rng(14);
    for _ in 0..20 {
        let x = K256::from_k(r.k());
        let y = x.pow([u128::MAX, 0]);
        assert!(y == K256::ONE || y == K256::ZERO);
    }
}

#[test]
fn ext_members() {
    assert_eq!((K256::BYTES, K256::ETA, K256::KAPPA, K256::SIGMA), (32, 16, 8, 8));
    assert_eq!(1usize << K256::SIGMA, 8 * K256::BYTES);
    let mut r = Rng(15);
    for _ in 0..100 {
        let c = r.i();
        for a in 0..16 {
            let x = <K256 as Ext>::from_i(c) * <K256 as Ext>::beta(a);
            for b in 0..16 {
                assert_eq!(<K256 as Ext>::coord(x, b), if b == a { c } else { I(0) });
            }
        }
        let k = rk256(&mut r);
        assert_eq!(<K256 as Ext>::mul_i(k, c), k * <K256 as Ext>::from_i(c));
        let cs: Vec<I> = (0..16).map(|_| r.i()).collect();
        let kk = <K256 as Ext>::from_coords(&cs);
        assert!((0..16).all(|a| <K256 as Ext>::coord(kk, a) == cs[a]));
        assert!([0usize, 1, 15, 16, 77, 128, 255].iter().all(|&u| <K256 as Ext>::bit(k, u) == (k.0[u / 128] >> (u % 128) & 1 == 1)));
        let mut b = Vec::new();
        Ext::ser(k, &mut b);
        assert_eq!(b.len(), 32);
        assert_eq!(<K256 as Ext>::de(&b), Some(k));
    }
    assert_eq!(<K256 as Ext>::de(&[0u8; 31]), None);
    assert_eq!(<K256 as Ext>::de(&[0u8; 33]), None);
    let (mut s, mut t) = (StdRng::seed_from_u64(7), StdRng::seed_from_u64(7));
    let mut buf = [0u8; 32];
    t.fill_bytes(&mut buf);
    let want = K256([u128::from_le_bytes(buf[..16].try_into().unwrap()), u128::from_le_bytes(buf[16..].try_into().unwrap())]);
    assert_eq!(<K256 as Ext>::random(&mut s), want);
    let us: Vec<K256> = (0..256usize).map(|u| K256(if u < 128 { [1u128 << u, 0] } else { [0, 1u128 << (u - 128)] })).collect();
    assert_eq!(rank_f2_ext(&us), 256);
}
