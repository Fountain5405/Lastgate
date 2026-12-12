//! Binary tower fields I = T_4 = GF(2^16), K = T_7 = GF(2^128) and K256 = T_8 = GF(2^256), and the `Ext` trait both K and K256 implement (spec 1.1, 1.6, 9).
//! T_{k+1} = T_k[X_k] / (X_k^2 + X_{k-1} X_k + 1), X_{-1} = 1; an element of T_k is a 2^k-bit integer.

use rand::{CryptoRng, Rng};
use std::fmt::Debug;
use std::hash::Hash;
use std::iter::Sum;
use std::ops::{Add, AddAssign, Mul, MulAssign};
use std::sync::OnceLock;

/// An element of T_4; `I(j)` is elem(j).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct I(pub u16);
/// An element of T_7; `K(j)` is elem(j).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct K(pub u128);

/// Multiplication by alpha = X_{k-1} in T_k: (a0, a1) -> (a1, a0 + alpha_{k-1} a1); the identity in T_0.
fn mul_alpha(k: u32, x: u128) -> u128 {
    if k == 0 {
        return x;
    }
    let h = 1u32 << (k - 1);
    let (x0, x1) = (x & ((1u128 << h) - 1), x >> h);
    x1 | ((x0 ^ mul_alpha(k - 1, x1)) << h)
}

/// Product in T_k (k <= 7) by the Karatsuba recursion of spec 1.1 down to T_0.
pub fn mul_tower(k: u32, a: u128, b: u128) -> u128 {
    assert!(k <= 7);
    if k == 0 {
        return a & b & 1;
    }
    let h = 1u32 << (k - 1);
    let m = (1u128 << h) - 1;
    let (a0, a1, b0, b1) = (a & m, (a >> h) & m, b & m, (b >> h) & m);
    let lo = mul_tower(k - 1, a0, b0);
    let hi = mul_tower(k - 1, a1, b1);
    let mid = mul_tower(k - 1, a0 ^ a1, b0 ^ b1);
    (lo ^ hi) | ((mid ^ lo ^ hi ^ mul_alpha(k - 1, hi)) << h)
}

const GEN_I: u16 = 0xE2DE;

struct Tables {
    log: Vec<u16>,
    exp: Vec<u16>, // doubled, so that exp[log a + log b] needs no reduction
}

fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let mut log = vec![u16::MAX; 65536];
        let mut exp = vec![0u16; 2 * 65535];
        let mut x = 1u16;
        for i in 0..65535usize {
            assert_eq!(log[x as usize], u16::MAX, "I generator has a short cycle");
            log[x as usize] = i as u16;
            exp[i] = x;
            exp[i + 65535] = x;
            x = mul_tower(4, x.into(), GEN_I.into()) as u16;
        }
        assert_eq!(x, 1);
        Tables { log, exp }
    })
}

fn imul(a: u16, b: u16) -> u16 {
    if a == 0 || b == 0 {
        return 0;
    }
    let t = tables();
    t.exp[t.log[a as usize] as usize + t.log[b as usize] as usize]
}

// T_5, T_6, T_7 by Karatsuba over the I tables. alpha of T_4, T_5, T_6 is X_3, X_4, X_5.
fn ma5(x: u32) -> u32 {
    let (x0, x1) = ((x & 0xffff) as u16, (x >> 16) as u16);
    x1 as u32 | ((x0 ^ imul(0x0100, x1)) as u32) << 16
}
fn ma6(x: u64) -> u64 {
    let (x0, x1) = (x as u32, (x >> 32) as u32);
    x1 as u64 | ((x0 ^ ma5(x1)) as u64) << 32
}
fn mul5(a: u32, b: u32) -> u32 {
    let (a0, a1, b0, b1) = ((a & 0xffff) as u16, (a >> 16) as u16, (b & 0xffff) as u16, (b >> 16) as u16);
    let (lo, hi, mid) = (imul(a0, b0), imul(a1, b1), imul(a0 ^ a1, b0 ^ b1));
    (lo ^ hi) as u32 | ((mid ^ lo ^ hi ^ imul(0x0100, hi)) as u32) << 16
}
fn mul6(a: u64, b: u64) -> u64 {
    let (a0, a1, b0, b1) = (a as u32, (a >> 32) as u32, b as u32, (b >> 32) as u32);
    let (lo, hi, mid) = (mul5(a0, b0), mul5(a1, b1), mul5(a0 ^ a1, b0 ^ b1));
    (lo ^ hi) as u64 | ((mid ^ lo ^ hi ^ ma5(hi)) as u64) << 32
}
fn mul7(a: u128, b: u128) -> u128 {
    let (a0, a1, b0, b1) = (a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64);
    let (lo, hi, mid) = (mul6(a0, b0), mul6(a1, b1), mul6(a0 ^ a1, b0 ^ b1));
    (lo ^ hi) as u128 | ((mid ^ lo ^ hi ^ ma6(hi)) as u128) << 64
}

macro_rules! ops {
    ($t:ident, $mul:expr) => {
        impl Add for $t {
            type Output = $t;
            fn add(self, o: $t) -> $t {
                $t(self.0 ^ o.0)
            }
        }
        impl AddAssign for $t {
            fn add_assign(&mut self, o: $t) {
                self.0 ^= o.0;
            }
        }
        impl Mul for $t {
            type Output = $t;
            fn mul(self, o: $t) -> $t {
                $t($mul(self.0, o.0))
            }
        }
        impl MulAssign for $t {
            fn mul_assign(&mut self, o: $t) {
                *self = *self * o;
            }
        }
        impl Sum for $t {
            fn sum<It: Iterator<Item = $t>>(it: It) -> $t {
                it.fold($t::ZERO, |a, b| a + b)
            }
        }
        impl $t {
            pub const ZERO: $t = $t(0);
            pub const ONE: $t = $t(1);
            pub fn pow(self, mut e: u128) -> $t {
                let (mut r, mut b) = ($t::ONE, self);
                while e > 0 {
                    if e & 1 == 1 {
                        r *= b;
                    }
                    b *= b;
                    e >>= 1;
                }
                r
            }
            /// `None` for zero.
            pub fn inv(self) -> Option<$t> {
                (self != $t::ZERO).then(|| self.pow(u128::from(<$t>::ORDER_MINUS_TWO)))
            }
        }
    };
}
impl I {
    const ORDER_MINUS_TWO: u16 = u16::MAX - 1;
}
impl K {
    const ORDER_MINUS_TWO: u128 = u128::MAX - 1;
}
ops!(I, imul);
ops!(K, mul7);

impl K {
    pub fn from_i(c: I) -> K {
        K(c.0.into())
    }
    /// Product with an element of I, coordinatewise (c * beta_a is c << 16a).
    pub fn mul_i(self, c: I) -> K {
        K((0..8).fold(0u128, |r, a| r | u128::from(imul(self.coord(a).0, c.0)) << (16 * a)))
    }
    /// Coordinate `a < 8` over I: bits 16a .. 16a+15.
    pub fn coord(self, a: usize) -> I {
        I((self.0 >> (16 * a)) as u16)
    }
    pub fn from_coords(c: [I; 8]) -> K {
        K(c.iter().enumerate().fold(0u128, |r, (a, x)| r | u128::from(x.0) << (16 * a)))
    }
    /// Coordinate `u < 128` over F.
    pub fn bit(self, u: usize) -> bool {
        self.0 >> u & 1 == 1
    }
}

pub fn ser_i(x: I, out: &mut Vec<u8>) {
    out.extend_from_slice(&x.0.to_le_bytes());
}
pub fn ser_k(x: K, out: &mut Vec<u8>) {
    out.extend_from_slice(&x.0.to_le_bytes());
}
/// `None` only for a wrong length.
pub fn de_i(b: &[u8]) -> Option<I> {
    Some(I(u16::from_le_bytes(b.try_into().ok()?)))
}
/// `None` only for a wrong length.
pub fn de_k(b: &[u8]) -> Option<K> {
    Some(K(u128::from_le_bytes(b.try_into().ok()?)))
}

pub fn bit_table(v: &[bool]) -> Vec<K> {
    v.iter().map(|&b| if b { K::ONE } else { K::ZERO }).collect()
}

/// One 2-byte fill (one 32-bit word of a `StdRng`).
pub fn rand_i<R: Rng + CryptoRng>(rng: &mut R) -> I {
    let mut b = [0u8; 2];
    rng.fill_bytes(&mut b);
    I(u16::from_le_bytes(b))
}

/// One fill of 2n bytes.
pub fn rand_i_vec<R: Rng + CryptoRng>(rng: &mut R, n: usize) -> Vec<I> {
    let mut b = vec![0u8; 2 * n];
    rng.fill_bytes(&mut b);
    b.chunks_exact(2).map(|c| I(u16::from_le_bytes([c[0], c[1]]))).collect()
}

/// Challenge field K of degree [K : I] = ETA over I (spec 1.1): GF(2^128) or GF(2^256).
pub trait Ext:
    Copy + Debug + Default + Eq + Hash + Send + Sync + 'static + Add<Output = Self> + AddAssign + Mul<Output = Self> + MulAssign + Sum
{
    /// Bytes of one element: 16 | 32.
    const BYTES: usize;
    /// [K : I], the I-coordinates: 8 | 16.
    const ETA: usize;
    /// log2 [K : F]: r'' has KAPPA coordinates, 2^KAPPA mask bits per v (7 | 8).
    const KAPPA: u32;
    /// Hiding predicate (3.9): rank 2^i for i <= SIGMA, then != ONE (7 | 8).
    const SIGMA: u32;
    const ZERO: Self;
    const ONE: Self;
    fn elem(j: u128) -> Self;
    /// elem(1 << 16a), a < ETA.
    fn beta(a: usize) -> Self;
    fn from_i(c: I) -> Self;
    fn mul_i(self, c: I) -> Self;
    fn coord(self, a: usize) -> I;
    /// ETA entries.
    fn from_coords(c: &[I]) -> Self;
    /// Coordinate `u < 2^KAPPA` over F.
    fn bit(self, u: usize) -> bool;
    fn inv(self) -> Option<Self>;
    /// BYTES, little-endian.
    fn ser(self, out: &mut Vec<u8>);
    /// `None` only for a wrong length.
    fn de(b: &[u8]) -> Option<Self>;
    /// One fill of BYTES bytes, little-endian.
    fn random<R: Rng + CryptoRng>(rng: &mut R) -> Self;
    fn rank_f2(v: &[Self]) -> usize;
}

impl Ext for K {
    const BYTES: usize = 16;
    const ETA: usize = 8;
    const KAPPA: u32 = 7;
    const SIGMA: u32 = 7;
    const ZERO: K = K::ZERO;
    const ONE: K = K::ONE;
    fn elem(j: u128) -> K {
        K(j)
    }
    fn beta(a: usize) -> K {
        K(1u128 << (16 * a))
    }
    fn from_i(c: I) -> K {
        K::from_i(c)
    }
    fn mul_i(self, c: I) -> K {
        K::mul_i(self, c)
    }
    fn coord(self, a: usize) -> I {
        K::coord(self, a)
    }
    fn from_coords(c: &[I]) -> K {
        K::from_coords(c.try_into().expect("8 coordinates"))
    }
    fn bit(self, u: usize) -> bool {
        K::bit(self, u)
    }
    fn inv(self) -> Option<K> {
        K::inv(self)
    }
    fn ser(self, out: &mut Vec<u8>) {
        ser_k(self, out)
    }
    fn de(b: &[u8]) -> Option<K> {
        de_k(b)
    }
    fn random<R: Rng + CryptoRng>(rng: &mut R) -> K {
        let mut b = [0u8; 16];
        rng.fill_bytes(&mut b);
        K(u128::from_le_bytes(b))
    }
    fn rank_f2(v: &[K]) -> usize {
        rank_bits(v)
    }
}

/// An element of T_8; `K256([lo, hi])` has bits 0..127 in `lo` and 128..255 in `hi`, so `K256([j, 0])` is elem(j).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct K256(pub [u128; 2]);

fn ma7(x: u128) -> u128 {
    let (x0, x1) = (x as u64, (x >> 64) as u64);
    x1 as u128 | ((x0 ^ ma6(x1)) as u128) << 64
}

/// Product in T_8 by the Karatsuba step of spec 1.1 over `mul_tower(7, ..)` and `mul_alpha(7, ..)` (reference).
pub fn mul_tower8(a: [u128; 2], b: [u128; 2]) -> [u128; 2] {
    let (lo, hi, mid) = (mul_tower(7, a[0], b[0]), mul_tower(7, a[1], b[1]), mul_tower(7, a[0] ^ a[1], b[0] ^ b[1]));
    [lo ^ hi, mid ^ lo ^ hi ^ mul_alpha(7, hi)]
}

fn mul8(a: [u128; 2], b: [u128; 2]) -> [u128; 2] {
    let (lo, hi, mid) = (mul7(a[0], b[0]), mul7(a[1], b[1]), mul7(a[0] ^ a[1], b[0] ^ b[1]));
    [lo ^ hi, mid ^ lo ^ hi ^ ma7(hi)]
}

impl Add for K256 {
    type Output = K256;
    fn add(self, o: K256) -> K256 {
        K256([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1]])
    }
}
impl AddAssign for K256 {
    fn add_assign(&mut self, o: K256) {
        *self = *self + o;
    }
}
impl Mul for K256 {
    type Output = K256;
    fn mul(self, o: K256) -> K256 {
        K256(mul8(self.0, o.0))
    }
}
impl MulAssign for K256 {
    fn mul_assign(&mut self, o: K256) {
        *self = *self * o;
    }
}
impl Sum for K256 {
    fn sum<It: Iterator<Item = K256>>(it: It) -> K256 {
        it.fold(K256::ZERO, |a, b| a + b)
    }
}
impl K256 {
    pub const ZERO: K256 = K256([0, 0]);
    pub const ONE: K256 = K256([1, 0]);
    pub fn from_k(x: K) -> K256 {
        K256([x.0, 0])
    }
    /// `self^e` with e = e[0] + 2^128 e[1].
    pub fn pow(self, e: [u128; 2]) -> K256 {
        let (mut r, mut b) = (K256::ONE, self);
        for i in 0..256 {
            if e[i / 128] >> (i % 128) & 1 == 1 {
                r *= b;
            }
            b *= b;
        }
        r
    }
}

impl Ext for K256 {
    const BYTES: usize = 32;
    const ETA: usize = 16;
    const KAPPA: u32 = 8;
    const SIGMA: u32 = 8;
    const ZERO: K256 = K256::ZERO;
    const ONE: K256 = K256::ONE;
    fn elem(j: u128) -> K256 {
        K256([j, 0])
    }
    fn beta(a: usize) -> K256 {
        K256(if a < 8 { [1u128 << (16 * a), 0] } else { [0, 1u128 << (16 * (a - 8))] })
    }
    fn from_i(c: I) -> K256 {
        K256([c.0.into(), 0])
    }
    fn mul_i(self, c: I) -> K256 {
        K256(self.0.map(|w| Ext::mul_i(K(w), c).0))
    }
    fn coord(self, a: usize) -> I {
        I((self.0[a / 8] >> (16 * (a % 8))) as u16)
    }
    fn from_coords(c: &[I]) -> K256 {
        assert_eq!(c.len(), 16);
        K256([<K as Ext>::from_coords(&c[..8]).0, <K as Ext>::from_coords(&c[8..]).0])
    }
    fn bit(self, u: usize) -> bool {
        self.0[u / 128] >> (u % 128) & 1 == 1
    }
    fn inv(self) -> Option<K256> {
        (self != K256::ZERO).then(|| self.pow([u128::MAX - 1, u128::MAX]))
    }
    fn ser(self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0[0].to_le_bytes());
        out.extend_from_slice(&self.0[1].to_le_bytes());
    }
    fn de(b: &[u8]) -> Option<K256> {
        (b.len() == 32).then(|| K256([u128::from_le_bytes(b[..16].try_into().expect("16 bytes")), u128::from_le_bytes(b[16..].try_into().expect("16 bytes"))]))
    }
    fn random<R: Rng + CryptoRng>(rng: &mut R) -> K256 {
        let mut b = [0u8; 32];
        rng.fill_bytes(&mut b);
        K256::de(&b).expect("32 bytes")
    }
    fn rank_f2(v: &[K256]) -> usize {
        rank_bits(v)
    }
}

/// Rank over F of the elements as bit vectors of 8 BYTES bits (Gaussian elimination, little-endian words).
fn rank_bits<E: Ext>(v: &[E]) -> usize {
    let words = E::BYTES / 8;
    let mut basis: Vec<Option<Vec<u64>>> = vec![None; 8 * E::BYTES]; // basis[h] has highest set bit h
    let mut rank = 0;
    for &e in v {
        let mut b = Vec::with_capacity(E::BYTES);
        e.ser(&mut b);
        let mut x: Vec<u64> = (0..words).map(|w| u64::from_le_bytes(b[8 * w..8 * w + 8].try_into().expect("8 bytes"))).collect();
        while let Some(w) = (0..words).rev().find(|&w| x[w] != 0) {
            let h = 64 * w + 63 - x[w].leading_zeros() as usize;
            match &basis[h] {
                None => {
                    basis[h] = Some(x);
                    rank += 1;
                    break;
                }
                Some(bs) => x.iter_mut().zip(bs).for_each(|(a, b)| *a ^= b),
            }
        }
    }
    rank
}

/// Rank of the elements as vectors in F^128 (Gaussian elimination); K-typed for D3a's call sites.
pub fn rank_f2(v: &[K]) -> usize {
    rank_f2_ext(v)
}

/// `rank_f2` over any challenge field.
pub fn rank_f2_ext<E: Ext>(v: &[E]) -> usize {
    E::rank_f2(v)
}

/// `bit_table` over any challenge field (`bit_table` itself stays K-typed for D3a's call sites).
pub fn bit_table_ext<E: Ext>(v: &[bool]) -> Vec<E> {
    v.iter().map(|&b| if b { E::ONE } else { E::ZERO }).collect()
}

/// eq(a, b) = prod (1 + a_i + b_i).
pub fn eq_eval<E: Ext>(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(E::ONE, |r, (&x, &y)| r * (E::ONE + x + y))
}

/// eq(a, x) for x < 2^len; bit i-1 of x is variable i.
pub fn eq_table<E: Ext>(a: &[E]) -> Vec<E> {
    let mut t = vec![E::ONE];
    for &ai in a {
        let n = t.len();
        t.resize(2 * n, E::ZERO);
        for x in 0..n {
            t[n + x] = t[x] * ai;
            t[x] = t[x] * (E::ONE + ai);
        }
    }
    t
}

/// Lag(xs; z)_i = prod_{j != i} (z + x_j) / (x_i + x_j). The nodes must be distinct (panics otherwise).
pub fn lagrange_at<E: Ext>(xs: &[E], z: E) -> Vec<E> {
    (0..xs.len())
        .map(|i| {
            let (mut num, mut den) = (E::ONE, E::ONE);
            for (_, &xj) in xs.iter().enumerate().filter(|&(j, _)| j != i) {
                num *= z + xj;
                den *= xs[i] + xj;
            }
            num * den.inv().expect("lagrange nodes must be distinct")
        })
        .collect()
}
