// Adapted from prototype/smallwood/src/poly.rs (D1, commit be5f685). Changes: characteristic 2
// (minus is plus, no negation); points are elem(j) (spec 1.5) instead of powers of a generator, so
// `eval_on_dom` is Horner per point instead of an NTT; coefficients in I or K through `Val`; added
// polynomial arithmetic over K (`mul_k`, `div_rem_k`, `div_exact_k`, `interpolate_k`, `eval_k`).
//! Polynomials with coefficients in I or K, lowest degree first (spec 1.5).
use crate::field::{Ext, I};

/// Coefficient type with addition and multiplication by an element of I.
pub trait Val: Copy + Default + PartialEq + core::ops::Add<Output = Self> + core::ops::AddAssign {
    fn mul_i(self, c: I) -> Self;
}
impl Val for I {
    fn mul_i(self, c: I) -> I {
        self * c
    }
}
impl<E: Ext> Val for E {
    fn mul_i(self, c: I) -> E {
        Ext::mul_i(self, c)
    }
}

/// e_j = elem(j), j < N (N <= 2^15 by the parameter rules).
pub fn dom_point(j: usize) -> I {
    I(u16::try_from(j).expect("leaf index below 2^16"))
}

/// c_j = elem(N + j).
pub fn om_point(n_leaves: usize, j: usize) -> I {
    dom_point(n_leaves + j)
}

/// Point type of the interpolation body: I or K.
trait Pt: Copy + core::ops::Add<Output = Self> + core::ops::Mul<Output = Self> {
    const ZERO: Self;
    const ONE: Self;
    fn inv_nz(self) -> Self;
}
impl Pt for I {
    const ZERO: I = I::ZERO;
    const ONE: I = I::ONE;
    fn inv_nz(self) -> I {
        self.inv().expect("distinct points")
    }
}
impl<E: Ext> Pt for E {
    const ZERO: E = <E as Ext>::ZERO;
    const ONE: E = <E as Ext>::ONE;
    fn inv_nz(self) -> E {
        Ext::inv(self).expect("distinct points")
    }
}

/// Lagrange interpolation; `scale(y, c)` is y times the point-type element c.
fn lagrange<X: Pt, T: Copy + Default + core::ops::AddAssign>(xs: &[X], ys: &[T], scale: impl Fn(T, X) -> T) -> Vec<T> {
    let k = xs.len();
    assert_eq!(k, ys.len());
    // master = prod (X + x_i), degree k.
    let mut master = vec![X::ZERO; k + 1];
    master[0] = X::ONE;
    for (i, &x) in xs.iter().enumerate() {
        for d in (0..=i + 1).rev() {
            let lower = if d > 0 { master[d - 1] } else { X::ZERO };
            master[d] = lower + x * master[d];
        }
    }
    let mut out = vec![T::default(); k];
    let mut q = vec![X::ZERO; k];
    for (i, &x) in xs.iter().enumerate() {
        // q = master / (X + x_i) by synthetic division.
        let mut carry = X::ZERO;
        for d in (0..k).rev() {
            carry = master[d + 1] + carry * x;
            q[d] = carry;
        }
        // q(x_i) = prod_{j != i} (x_i + x_j)
        let w = scale(ys[i], q.iter().rev().fold(X::ZERO, |a, &c| a * x + c).inv_nz());
        for d in 0..k {
            out[d] += scale(w, q[d]);
        }
    }
    out
}

/// The polynomial of degree < xs.len() through (xs[i], ys[i]); O(k^2).
/// The xs must be distinct and the lengths equal (panics otherwise).
pub fn interpolate<T: Val>(xs: &[I], ys: &[T]) -> Vec<T> {
    lagrange(xs, ys, T::mul_i)
}

/// Horner evaluation.
pub fn eval<T: Val>(coeffs: &[T], x: I) -> T {
    coeffs.iter().rev().fold(T::default(), |a, &c| a.mul_i(x) + c)
}

/// Values at e_0 .. e_{N-1}.
pub fn eval_on_dom(coeffs: &[I], n_leaves: usize) -> Vec<I> {
    (0..n_leaves).map(|j| eval(coeffs, dom_point(j))).collect()
}

/// As `interpolate`, for points in any E: Ext.
pub fn interpolate_k<E: Ext>(xs: &[E], ys: &[E]) -> Vec<E> {
    lagrange(xs, ys, |y, c| y * c)
}

/// Horner evaluation at a point of E.
pub fn eval_k<E: Ext>(coeffs: &[E], x: E) -> E {
    coeffs.iter().rev().fold(E::ZERO, |a, &c| a * x + c)
}

/// Product; length a.len() + b.len() - 1 (empty if either is empty).
pub fn mul_k<E: Ext>(a: &[E], b: &[E]) -> Vec<E> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut out = vec![E::ZERO; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out
}

/// (quotient, remainder) with a = q b + r, r of length deg b (b without its zero high coefficients).
/// The quotient has length a.len() - deg b (empty if a is shorter than b). Panics if b is zero.
pub fn div_rem_k<E: Ext>(a: &[E], b: &[E]) -> (Vec<E>, Vec<E>) {
    let bl = b.iter().rposition(|&c| c != E::ZERO).expect("division by zero") + 1;
    let lead_inv = b[bl - 1].inv().expect("nonzero");
    let mut r = a.to_vec();
    let mut q = vec![E::ZERO; a.len().saturating_sub(bl - 1)];
    for i in (0..q.len()).rev() {
        let c = r[i + bl - 1] * lead_inv;
        q[i] = c;
        for (j, &y) in b[..bl].iter().enumerate() {
            r[i + j] += c * y;
        }
    }
    r.truncate(bl - 1);
    r.resize(bl - 1, E::ZERO);
    (q, r)
}

/// a / b when b divides a; `None` if the remainder is not zero or b is zero.
pub fn div_exact_k<E: Ext>(a: &[E], b: &[E]) -> Option<Vec<E>> {
    if b.iter().all(|&c| c == E::ZERO) {
        return None;
    }
    let (q, r) = div_rem_k(a, b);
    r.iter().all(|&c| c == E::ZERO).then_some(q)
}
