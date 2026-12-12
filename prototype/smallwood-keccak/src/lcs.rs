// Adapted from prototype/smallwood/src/lcs.rs (D1, commit be5f685). Changes: the committed vector is
// over I = GF(2^16) and constraints have coefficients in K (spec 3.4); `ParamSet` instead of
// `Params`; points are elem(j) (spec 1.5); the mask is K-valued over I and is fixed with the power
// sum pi_{k*} instead of dividing by s (spec 3.3); the verifier checks the shapes of E and of the
// opening before it evaluates anything, so it never panics.
//! SmallWood-LCS over I (spec 3.3 to 3.5, Figure 8).
use crate::decs::{DecsOpening, DecsProver, decs_verify, e_shape_ok};
use crate::field::{Ext, I, K, lagrange_at, rand_i};
use crate::merkle::Digest;
use crate::params::ParamSet;
use crate::poly::{dom_point, eval, interpolate, om_point};
use rand::{CryptoRng, Rng};

/// Sparse constraint sum coeff * u[pos] = rhs; pos < omega_lcs; zero coefficients are omitted.
#[derive(Clone, Debug, PartialEq)]
pub struct Constraint<E: Ext = K> {
    pub coeffs: Vec<(usize, E)>,
    pub rhs: E,
}

impl<E: Ext> Constraint<E> {
    /// sum coeff * u[pos]
    pub fn lhs(&self, u: &[I]) -> E {
        self.coeffs.iter().fold(E::ZERO, |a, &(p, x)| a + x.mul_i(u[p]))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LcsOpening {
    /// [j in E][i < n_tot]
    pub rows_at_e: Vec<Vec<I>>,
    pub decs: DecsOpening,
}

pub struct LcsProver {
    ps: ParamSet,
    /// n_tot coefficient vectors: P_0..P_{n_rows-1}, then M_{0,1}, M_{0,2}, M_{1,1}, ...
    rows: Vec<Vec<I>>,
    decs: DecsProver,
}

/// Position of coordinate `a < eta` of trace element `k` in u (spec 3.4).
pub fn trace_pos(ps: &ParamSet, k: usize, a: usize) -> usize {
    ps.shape.omega_i + ps.eta() * k + a
}

/// (k*, pi_{k*}): the smallest k < s with pi_k = sum over Om of x^k nonzero (spec 3.3).
pub fn power_sum_index(ps: &ParamSet) -> (usize, I) {
    (0..ps.s)
        .map(|k| (k, (0..ps.s).fold(I::ZERO, |a, j| a + om_point(ps.n_leaves, j).pow(k as u128))))
        .find(|&(_, p)| p != I::ZERO)
        .expect("Om is s distinct points (spec 3.3)")
}

/// Spec 3.3: n_m vectors of s + s' coefficients, M_{0,1}, M_{0,2}, M_{1,1}, ...; for each a,
/// sum over Om of M_{a,1} + x^s M_{a,2} is zero.
pub fn sample_mask_pieces<R: Rng + CryptoRng>(ps: &ParamSet, rng: &mut R) -> Vec<Vec<I>> {
    let (kstar, pi) = power_sum_index(ps);
    let pi_inv = pi.inv().expect("nonzero");
    let len = ps.s + ps.s_prime;
    let mut out = Vec::with_capacity(ps.n_m());
    for _ in 0..ps.eta() {
        let mut m1: Vec<I> = (0..len).map(|_| rand_i(rng)).collect();
        let m2: Vec<I> = (0..len).map(|_| rand_i(rng)).collect();
        let sigma = (0..ps.s).fold(I::ZERO, |acc, j| {
            let x = om_point(ps.n_leaves, j);
            acc + eval(&m1, x) + x.pow(ps.s as u128) * eval(&m2, x)
        });
        m1[kstar] += sigma * pi_inv;
        out.push(m1);
        out.push(m2);
    }
    out
}

/// M(z) from the n_m values M_{a,b}(z): coordinate a is M_{a,1}(z) + z^s M_{a,2}(z).
pub fn mask_at(ps: &ParamSet, piece_vals: &[I], z: I) -> K {
    mask_at_ext(ps, piece_vals, z)
}

/// `mask_at` over any challenge field (`mask_at` stays K-typed for D3a's call sites).
pub fn mask_at_ext<E: Ext>(ps: &ParamSet, piece_vals: &[I], z: I) -> E {
    assert!(ps.field_ok::<E>(), "challenge field does not match the mode");
    let zs = z.pow(ps.s as u128);
    let c: Vec<I> = (0..E::ETA).map(|a| piece_vals[2 * a] + zs * piece_vals[2 * a + 1]).collect();
    E::from_coords(&c)
}

/// abar = sum_k gamma_k a_k, padded with zeros to n_rows * s. None if a position is >= omega_lcs.
fn abar<E: Ext>(ps: &ParamSet, gammas: &[E], cs: &[Constraint<E>]) -> Option<Vec<E>> {
    let mut v = vec![E::ZERO; ps.n_rows * ps.s];
    for (g, c) in gammas.iter().zip(cs) {
        for &(i, a) in &c.coeffs {
            if i >= ps.omega_lcs {
                return None;
            }
            v[i] += *g * a;
        }
    }
    Some(v)
}

impl LcsProver {
    /// `u`: omega_lcs words. Spec 3.4.
    pub fn commit<R: Rng + CryptoRng>(ps: &ParamSet, u: &[I], rng: &mut R) -> LcsProver {
        assert_eq!(u.len(), ps.omega_lcs);
        let (s, sp) = (ps.s, ps.s_prime);
        let xs: Vec<I> = (0..s + sp).map(|j| om_point(ps.n_leaves, j)).collect();
        let mut rows: Vec<Vec<I>> = (0..ps.n_rows)
            .map(|i| {
                let ys: Vec<I> = (0..s + sp)
                    .map(|j| if j < s { u.get(i * s + j).copied().unwrap_or(I::ZERO) } else { rand_i(rng) })
                    .collect();
                interpolate(&xs, &ys)
            })
            .collect();
        rows.extend(sample_mask_pieces(ps, rng));
        let decs = DecsProver::commit(ps, &rows, rng);
        LcsProver { ps: ps.clone(), rows, decs }
    }

    pub fn decs(&mut self) -> &mut DecsProver {
        &mut self.decs
    }

    /// Spec 3.5 prove: the 2s + s' coefficients of Q = M + sum_i Abar_i P_i, lowest degree first.
    pub fn q<E: Ext>(&self, gammas: &[E], cs: &[Constraint<E>]) -> Vec<E> {
        let ps = &self.ps;
        assert!(ps.field_ok::<E>(), "challenge field does not match the mode");
        let ab = abar(ps, gammas, cs).expect("constraint position >= omega_lcs");
        let xs: Vec<I> = (0..ps.s).map(|j| om_point(ps.n_leaves, j)).collect();
        let mut q = vec![E::ZERO; ps.d_q() + 1];
        for i in 0..ps.n_rows {
            let a = interpolate(&xs, &ab[i * ps.s..(i + 1) * ps.s]);
            for (x, &ax) in a.iter().enumerate() {
                for (y, &py) in self.rows[i].iter().enumerate() {
                    q[x + y] += ax.mul_i(py);
                }
            }
        }
        for a in 0..E::ETA {
            let beta = |c: I| E::beta(a).mul_i(c);
            for (y, &c) in self.rows[ps.n_rows + 2 * a].iter().enumerate() {
                q[y] += beta(c);
            }
            for (y, &c) in self.rows[ps.n_rows + 2 * a + 1].iter().enumerate() {
                q[ps.s + y] += beta(c);
            }
        }
        q
    }

    /// `e`: strictly increasing leaf indices below N; `decs().h_r` must have been called.
    pub fn open(&self, e: &[usize]) -> LcsOpening {
        LcsOpening { rows_at_e: e.iter().map(|&j| self.decs.row_values(j)).collect(), decs: self.decs.open(e) }
    }
}

/// Spec 3.5 verify. Returns false, never panics, on any input.
#[allow(clippy::too_many_arguments)]
pub fn lcs_verify<E: Ext>(
    ps: &ParamSet,
    root: &Digest,
    decs_gamma: &[I],
    h_r: &Digest,
    gammas: &[E],
    cs: &[Constraint<E>],
    q: &[E],
    e: &[usize],
    op: &LcsOpening,
) -> bool {
    if !ps.field_ok::<E>() {
        return false;
    }
    let (s, sp, nr, nt) = (ps.s, ps.s_prime, ps.n_rows, ps.n_tot());
    // Shapes; E strictly increasing and below N, so every point used below is distinct and valid.
    if q.len() != ps.d_q() + 1
        || gammas.len() != cs.len()
        || !e_shape_ok(ps, e)
        || op.rows_at_e.len() != sp
        || op.rows_at_e.iter().any(|r| r.len() != nt)
    {
        return false;
    }
    let Some(ab) = abar(ps, gammas, cs) else { return false };
    // Sum of Q over Om.
    let om: Vec<I> = (0..s).map(|j| om_point(ps.n_leaves, j)).collect();
    let sum = om.iter().fold(E::ZERO, |a, &x| a + eval(q, x));
    let want = gammas.iter().zip(cs).fold(E::ZERO, |a, (g, c)| a + *g * c.rhs);
    if sum != want {
        return false;
    }
    // Q(z) = M(z) + sum_i Abar_i(z) P_i(z) on E.
    let om_k: Vec<E> = om.iter().map(|&x| E::from_i(x)).collect();
    for (&j, row) in e.iter().zip(&op.rows_at_e) {
        let z = dom_point(j);
        // Lagrange basis of Om at z lies in I.
        let lz: Vec<I> = lagrange_at(&om_k, E::from_i(z)).iter().map(|l| l.coord(0)).collect();
        let mut rhs: E = mask_at_ext(ps, &row[nr..], z);
        for i in 0..nr {
            let abar_z = ab[i * s..(i + 1) * s].iter().zip(&lz).fold(E::ZERO, |a, (&x, &l)| a + x.mul_i(l));
            rhs += abar_z.mul_i(row[i]);
        }
        if eval(q, z) != rhs {
            return false;
        }
    }
    decs_verify(ps, root, decs_gamma, h_r, e, &op.rows_at_e, &op.decs)
}
