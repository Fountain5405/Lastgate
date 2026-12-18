//! SmallWood-LCS (spec 3.3 to 3.5, Figure 8).
use crate::decs::{DecsOpening, DecsProver, decs_verify};
use crate::field::{Ext, F, coset_point, dom_point, lagrange_at, rand_f};
use crate::params::Params;
use crate::poly::{eval, interpolate};
use p3_field::{Field, PrimeCharacteristicRing};
use rand::{CryptoRng, Rng};

/// Sparse constraint <coeffs, u> = rhs; positions < vec_len.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constraint<K: Ext> {
    pub coeffs: Vec<(usize, K)>,
    pub rhs: K,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LcsOpening {
    /// [j in E][i < n_tot]
    pub rows_at_e: Vec<Vec<F>>,
    pub decs: DecsOpening,
}

pub struct LcsProver<K: Ext> {
    params: Params,
    /// n_tot coefficient vectors: P_0..P_{n-1}, then M_{0,1}, M_{0,2}, ...
    rows: Vec<Vec<F>>,
    decs: DecsProver,
    _k: std::marker::PhantomData<K>,
}

/// Test instrument (d1-zk-test negative controls): 0 = honest; 1 = cut each M_a deterministically
/// at degree s after sampling (spec 7.2); 2 + i = set Rnd[i][.] to zero.
#[cfg(feature = "test-instruments")]
pub mod zk_control {
    thread_local! { pub static MODE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }
    pub fn set(m: usize) {
        MODE.with(|c| c.set(m));
    }
    pub fn get() -> usize {
        MODE.with(|c| c.get())
    }
}

/// Spec 3.3: draw both pieces uniformly, then fix the constant coefficient of the first.
pub fn sample_mask_pieces<R: Rng + CryptoRng>(params: &Params, eta: usize, rng: &mut R) -> Vec<Vec<F>> {
    let (s, len) = (params.s, params.s + params.s_prime);
    let mut out = Vec::with_capacity(2 * eta);
    for _ in 0..eta {
        let mut m1: Vec<F> = (0..len).map(|_| rand_f(rng)).collect();
        let m2: Vec<F> = (0..len).map(|_| rand_f(rng)).collect();
        let sigma = (0..s).fold(F::ZERO, |acc, j| {
            let x = coset_point(j);
            acc + eval(&m1, x) + x.exp_u64(s as u64) * eval(&m2, x)
        });
        m1[0] -= sigma * F::from_usize(s).inverse();
        #[cfg(feature = "test-instruments")]
        if zk_control::get() == 1 {
            // M_a = m1 + X^s m2 (degree <= 2s + s' - 1); M_{a,1} := its low s coefficients, M_{a,2} := the rest
            let mut ma = vec![F::ZERO; s + len];
            m1.iter().enumerate().for_each(|(d, &c)| ma[d] += c);
            m2.iter().enumerate().for_each(|(d, &c)| ma[s + d] += c);
            let (lo, hi) = ma.split_at(s);
            let (mut c1, c2) = (lo.to_vec(), hi.to_vec());
            c1.resize(len, F::ZERO);
            out.push(c1);
            out.push(c2);
            continue;
        }
        out.push(m1);
        out.push(m2);
    }
    out
}

/// abar = sum_k gamma_k a_k, padded with zeros to n * s. None if a position is >= vec_len.
pub(crate) fn abar<K: Ext>(params: &Params, gammas: &[K], constraints: &[Constraint<K>]) -> Option<Vec<K>> {
    let mut v = vec![K::ZERO; params.n * params.s];
    for (g, c) in gammas.iter().zip(constraints) {
        for &(i, a) in &c.coeffs {
            if i >= params.vec_len {
                return None;
            }
            v[i] += *g * a;
        }
    }
    Some(v)
}

impl<K: Ext> LcsProver<K> {
    /// `u`: vec_len words. Spec 3.4.
    pub fn commit<R: Rng + CryptoRng>(params: &Params, u: &[F], rng: &mut R) -> LcsProver<K> {
        assert_eq!(u.len(), params.vec_len);
        assert_eq!(K::ETA, params.lambda.eta());
        let (s, sp) = (params.s, params.s_prime);
        let xs: Vec<F> = (0..s + sp).map(coset_point).collect();
        let mut rows: Vec<Vec<F>> = (0..params.n)
            .map(|i| {
                let ys: Vec<F> = (0..s + sp)
                    .map(|j| if j < s { u.get(i * s + j).copied().unwrap_or(F::ZERO) } else { rand_f(rng) })
                    .collect();
                #[cfg(feature = "test-instruments")]
                let ys = {
                    let mut ys = ys;
                    if zk_control::get() == 2 + i {
                        ys[s..].iter_mut().for_each(|y| *y = F::ZERO);
                    }
                    ys
                };
                interpolate(&xs, &ys)
            })
            .collect();
        rows.extend(sample_mask_pieces(params, K::ETA, rng));
        let decs = DecsProver::commit(params, &rows, rng);
        LcsProver { params: params.clone(), rows, decs, _k: std::marker::PhantomData }
    }

    pub fn decs(&mut self) -> &mut DecsProver {
        &mut self.decs
    }

    /// Spec 3.5 prove, step 3: the d_q + 1 coefficients of Q, lowest degree first.
    pub fn q(&self, gammas: &[K], constraints: &[Constraint<K>]) -> Vec<K> {
        let p = &self.params;
        let ab = abar(p, gammas, constraints).expect("constraint position >= vec_len");
        let xs: Vec<F> = (0..p.s).map(coset_point).collect();
        let mut q = vec![K::ZERO; p.d_q() + 1];
        for i in 0..p.n {
            let a = interpolate(&xs, &ab[i * p.s..(i + 1) * p.s]);
            for (x, &ax) in a.iter().enumerate() {
                for (y, &py) in self.rows[i].iter().enumerate() {
                    q[x + y] += ax * py;
                }
            }
        }
        for a in 0..K::ETA {
            let mut unit = vec![F::ZERO; K::ETA];
            unit[a] = F::ONE;
            let beta = K::from_coords(&unit);
            for (y, &c) in self.rows[p.n + 2 * a].iter().enumerate() {
                q[y] += beta * c;
            }
            for (y, &c) in self.rows[p.n + 2 * a + 1].iter().enumerate() {
                q[p.s + y] += beta * c;
            }
        }
        q
    }

    /// `e`: strictly increasing leaf indices; `decs().h_r` must have been called.
    pub fn open(&self, e: &[usize]) -> LcsOpening {
        LcsOpening { rows_at_e: e.iter().map(|&j| self.decs.row_values(j)).collect(), decs: self.decs.open(e) }
    }
}

/// Spec 3.5 verify. Returns false, never panics, on any input.
#[allow(clippy::too_many_arguments)]
pub fn lcs_verify<K: Ext>(
    params: &Params,
    root: &[u8],
    decs_gamma: &[F],
    h_r: &[u8],
    gammas: &[K],
    constraints: &[Constraint<K>],
    q_coeffs: &[K],
    e: &[usize],
    opening: &LcsOpening,
) -> bool {
    if params.validate().is_err() {
        return false;
    }
    let (s, sp, n, nt) = (params.s, params.s_prime, params.n, params.n_tot());
    if K::ETA != params.lambda.eta()
        || s + sp > 1024
        || n * s < params.vec_len
        || q_coeffs.len() != params.d_q() + 1
        || gammas.len() != constraints.len()
        || e.len() != sp
        || opening.rows_at_e.len() != sp
        || opening.rows_at_e.iter().any(|r| r.len() != nt)
    {
        return false;
    }
    let Some(ab) = abar(params, gammas, constraints) else { return false };
    // Check 3: sum of Q over Om.
    let om: Vec<F> = (0..s).map(coset_point).collect();
    let sum = om.iter().fold(K::ZERO, |a, &x| a + eval(q_coeffs, x));
    let want = gammas.iter().zip(constraints).fold(K::ZERO, |a, (g, c)| a + *g * c.rhs);
    if sum != want {
        return false;
    }
    // Check 5: Q(z) = M(z) + sum_i Abar_i(z) P_i(z) on E.
    for (&j, row) in e.iter().zip(&opening.rows_at_e) {
        let z = dom_point(params.log_n, j);
        let lz = lagrange_at(&om, K::from(z));
        let zs = z.exp_u64(s as u64);
        let m: Vec<F> = (0..K::ETA).map(|a| row[n + 2 * a] + zs * row[n + 2 * a + 1]).collect();
        let mut rhs = K::from_coords(&m);
        for i in 0..n {
            let abar_z = ab[i * s..(i + 1) * s].iter().zip(&lz).fold(K::ZERO, |a, (&x, &l)| a + x * l);
            rhs += abar_z * row[i];
        }
        if eval(q_coeffs, z) != rhs {
            return false;
        }
    }
    decs_verify(params, root, decs_gamma, h_r, e, &opening.rows_at_e, &opening.decs)
}
