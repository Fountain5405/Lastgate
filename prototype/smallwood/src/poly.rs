//! Polynomials over F with coefficients in F or an extension, lowest degree first.
use crate::field::{F, two_adic};
use p3_field::{ExtensionField, Field, PrimeCharacteristicRing};

/// The polynomial of degree < xs.len() through (xs[i], ys[i]); O(k^2).
/// The xs must be distinct and the lengths equal (panics otherwise).
pub fn interpolate<T: ExtensionField<F> + Copy>(xs: &[F], ys: &[T]) -> Vec<T> {
    let k = xs.len();
    assert_eq!(k, ys.len());
    // master = prod (X - x_i), degree k, coefficients in F.
    let mut master = vec![F::ZERO; k + 1];
    master[0] = F::ONE;
    for (i, &x) in xs.iter().enumerate() {
        for d in (0..=i + 1).rev() {
            let lower = if d > 0 { master[d - 1] } else { F::ZERO };
            master[d] = lower - x * master[d];
        }
    }
    let mut out = vec![T::ZERO; k];
    let mut q = vec![F::ZERO; k];
    for (i, &x) in xs.iter().enumerate() {
        // q = master / (X - x_i) by synthetic division.
        let mut carry = F::ZERO;
        for d in (0..k).rev() {
            carry = master[d + 1] + carry * x;
            q[d] = carry;
        }
        // q(x_i) = prod_{j != i} (x_i - x_j)
        let w = ys[i] * q.iter().rev().fold(F::ZERO, |a, &c| a * x + c).inverse();
        for d in 0..k {
            out[d] += w * q[d];
        }
    }
    out
}

/// Horner evaluation.
pub fn eval<T: ExtensionField<F> + Copy>(coeffs: &[T], x: F) -> T {
    coeffs.iter().rev().fold(T::ZERO, |a, &c| a * x + c)
}

/// Values at e_j = g^j, j < 2^log_n (radix-2 NTT; coefficients beyond 2^log_n wrap, as X^N = 1 on the domain).
pub fn eval_on_dom(coeffs: &[F], log_n: u32) -> Vec<F> {
    let n = 1usize << log_n;
    let mut a = vec![F::ZERO; n];
    for (i, &c) in coeffs.iter().enumerate() {
        a[i & (n - 1)] += c;
    }
    if log_n == 0 {
        return a;
    }
    for i in 0..n {
        let j = i.reverse_bits() >> (usize::BITS - log_n);
        if i < j {
            a.swap(i, j);
        }
    }
    for stage in 1..=log_n {
        let (len, half) = (1usize << stage, 1usize << (stage - 1));
        let w = two_adic(stage);
        let mut tw = Vec::with_capacity(half);
        let mut t = F::ONE;
        for _ in 0..half {
            tw.push(t);
            t *= w;
        }
        for chunk in a.chunks_exact_mut(len) {
            for k in 0..half {
                let (u, v) = (chunk[k], chunk[k + half] * tw[k]);
                chunk[k] = u + v;
                chunk[k + half] = u - v;
            }
        }
    }
    a
}
