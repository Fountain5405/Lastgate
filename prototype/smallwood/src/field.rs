//! Field helpers over KoalaBear and its two extensions (spec 1.1, 1.5, 1.6).
use p3_field::extension::{BinomialExtensionField, QuinticTrinomialExtensionField};
use rand::{CryptoRng, Rng};
use p3_field::{
    BasedVectorSpace, ExtensionField, Field, PrimeCharacteristicRing, PrimeField32, TwoAdicField,
};

pub type F = p3_koala_bear::KoalaBear;
/// F[X]/(X^5 + X^2 - 1), lambda = 128.
pub type K5 = QuinticTrinomialExtensionField<F>;
/// F[X]/(X^4 - 3), lambda = 100.
pub type K4 = BinomialExtensionField<F, 4>;

/// An extension of F with basis X^i, coordinate 0 first (spec 1.1).
pub trait Ext: ExtensionField<F> + Copy + Send + Sync {
    const ETA: usize;
    fn coords(&self) -> &[F];
    /// Panics unless `c.len() == ETA`.
    fn from_coords(c: &[F]) -> Self;
}

impl<K: ExtensionField<F> + Copy + Send + Sync> Ext for K {
    const ETA: usize = <K as BasedVectorSpace<F>>::DIMENSION;
    fn coords(&self) -> &[F] {
        self.as_basis_coefficients_slice()
    }
    fn from_coords(c: &[F]) -> Self {
        Self::from_basis_coefficients_slice(c).expect("wrong number of coordinates")
    }
}

/// A uniform element of F by rejection from 31-bit draws (spec 4.4); the one sampler of prover randomness.
pub fn rand_f<R: Rng + CryptoRng>(rng: &mut R) -> F {
    loop {
        let x = rng.next_u32() & 0x7fff_ffff;
        if x < F::ORDER_U32 {
            return F::from_u32(x);
        }
    }
}

pub fn ser_f(x: F, out: &mut Vec<u8>) {
    out.extend_from_slice(&x.as_canonical_u32().to_le_bytes());
}

pub fn ser_k<K: Ext>(x: &K, out: &mut Vec<u8>) {
    for c in x.coords() {
        ser_f(*c, out);
    }
}

/// None unless exactly 4 bytes and the value is below p.
pub fn de_f(b: &[u8]) -> Option<F> {
    let v = u32::from_le_bytes(b.try_into().ok()?);
    (v < F::ORDER_U32).then(|| F::from_u32(v))
}

/// None unless exactly 4 * ETA bytes, each word below p.
pub fn de_k<K: Ext>(b: &[u8]) -> Option<K> {
    if b.len() != 4 * K::ETA {
        return None;
    }
    let c = b.chunks_exact(4).map(de_f).collect::<Option<Vec<F>>>()?;
    Some(K::from_coords(&c))
}

/// g_k = 3^((p-1)/2^k) (spec 1.5).
pub fn two_adic(k: u32) -> F {
    F::two_adic_generator(k as usize)
}

/// e_j = g_{log_n}^j.
pub fn dom_point(log_n: u32, j: usize) -> F {
    two_adic(log_n).exp_u64(j as u64)
}

/// c_j = 3 * g_10^j.
pub fn coset_point(j: usize) -> F {
    F::from_u32(3) * dom_point(10, j)
}

/// Lagrange basis values L_i(z), i = 0..xs.len(), for distinct xs.
pub fn lagrange_at<K: Ext>(xs: &[F], z: K) -> Vec<K> {
    let n = xs.len();
    let mut suffix = vec![K::ONE; n + 1];
    for i in (0..n).rev() {
        suffix[i] = suffix[i + 1] * (z - K::from(xs[i]));
    }
    let mut prefix = K::ONE;
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let den = (0..n).filter(|&j| j != i).fold(F::ONE, |a, j| a * (xs[i] - xs[j]));
        out.push(prefix * suffix[i + 1] * K::from(den.inverse()));
        prefix *= z - K::from(xs[i]);
    }
    out
}
