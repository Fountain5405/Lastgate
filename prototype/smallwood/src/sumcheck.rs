//! Masked sum-check, S-box protocol and linearization (spec 3.6 to 3.8).
use crate::encoding::{direct_constraints, encoding};
use crate::field::{Ext, F, lagrange_at, ser_k};
use crate::lcs::Constraint;
use crate::params::{ELL, OMEGA, TAU_PRIME};
use crate::poly::interpolate;
use crate::transcript::{Transcript, label};
use p3_field::PrimeCharacteristicRing;
use sidecar::tx::Public;
use std::ops::{Add, Sub};

/// The 66 sent elements (spec 3.9 steps 6 to 9).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceMsgs<K: Ext> {
    /// 14 rounds of m_{i,1..4}
    pub rounds: [[K; 4]; ELL],
    /// m_S, m_A, m_B, m_E, m_sq, m_pq
    pub claims: [K; 6],
    pub q_lin: [K; 3],
    pub v: K,
}

/// Affine form in t: constant + one K coefficient per trace element.
#[derive(Clone)]
struct Aff<K: Ext> {
    c: K,
    t: [K; TAU_PRIME],
}

impl<K: Ext> Aff<K> {
    fn cst(c: K) -> Self {
        Aff { c, t: [K::ZERO; TAU_PRIME] }
    }
    /// The element t_k.
    fn var(k: usize) -> Self {
        let mut a = Self::cst(K::ZERO);
        a.t[k] = K::ONE;
        a
    }
    fn scale(&self, s: K) -> Self {
        Aff { c: self.c * s, t: self.t.map(|x| x * s) }
    }
    /// Coefficients of the constraint on the coordinates of t (spec 3.8).
    fn coords(&self) -> Vec<(usize, K)> {
        let mut out = Vec::new();
        for (k, psi) in self.t.iter().enumerate() {
            for a in 0..K::ETA {
                let mut unit = vec![F::ZERO; K::ETA];
                unit[a] = F::ONE;
                let c = *psi * K::from_coords(&unit);
                if c != K::ZERO {
                    out.push((OMEGA + k * K::ETA + a, c));
                }
            }
        }
        out
    }
}

impl<K: Ext> Add for Aff<K> {
    type Output = Self;
    fn add(self, o: Self) -> Self {
        Aff { c: self.c + o.c, t: std::array::from_fn(|i| self.t[i] + o.t[i]) }
    }
}

impl<K: Ext> Sub for Aff<K> {
    type Output = Self;
    fn sub(self, o: Self) -> Self {
        Aff { c: self.c - o.c, t: std::array::from_fn(|i| self.t[i] - o.t[i]) }
    }
}

fn absorb_ks<K: Ext>(tr: &mut Transcript, lab: u8, xs: &[K]) {
    let mut b = Vec::new();
    xs.iter().for_each(|x| ser_k(x, &mut b));
    tr.absorb(lab, &b);
}

fn nodes(n: u32) -> Vec<F> {
    (1..=n).map(F::from_u32).collect()
}

/// eq(g, x) for all x in [0, 2^len); variable 1 is the least significant bit.
fn eq_table<K: Ext>(g: &[K]) -> Vec<K> {
    let mut t = vec![K::ONE];
    for &gi in g {
        let n = t.len();
        let hi: Vec<K> = t.iter().map(|&x| x * gi).collect();
        t.extend(hi);
        (0..n).for_each(|x| t[x] *= K::ONE - gi);
    }
    t
}

fn eq_point<K: Ext>(g: &[K], r: &[K]) -> K {
    g.iter().zip(r).fold(K::ONE, |a, (&g, &r)| a * (g * r + (K::ONE - g) * (K::ONE - r)))
}

fn horner<K: Ext>(c: &[K], x: K) -> K {
    c.iter().rev().fold(K::ZERO, |a, &ci| a * x + ci)
}

fn derive_gamma<K: Ext>(tr: &Transcript) -> Vec<K> {
    let mut s = tr.chal(label::ZC);
    (0..ELL).map(|_| s.k()).collect()
}

/// Prover side of spec 3.9 steps 5 to 9.
pub fn ip_prove<K: Ext>(tr: &mut Transcript, rows: &[Vec<F>; 4], t: &[K]) -> TraceMsgs<K> {
    assert_eq!(t.len(), TAU_PRIME);
    let gamma = derive_gamma::<K>(tr);
    let mut tab: Vec<Vec<K>> = rows.iter().map(|v| v.iter().map(|&x| K::from(x)).collect()).collect();
    tab.push(eq_table(&gamma));
    let xs5: Vec<F> = (0..5).map(F::from_u32).collect();
    let (mut rounds, mut r, mut chat) = ([[K::ZERO; 4]; ELL], Vec::new(), K::ZERO);
    for i in 0..ELL {
        let half = tab[0].len() / 2;
        let mut gv = [K::ZERO; 4];
        for (jx, g) in gv.iter_mut().enumerate() {
            let x = K::from_u32(jx as u32 + 1);
            for p in 0..half {
                let u: Vec<K> = tab.iter().map(|b| b[2 * p] + x * (b[2 * p + 1] - b[2 * p])).collect();
                *g += u[4] * (u[0] * u[0] * u[0] + u[1] * u[2] - u[3]);
            }
        }
        let m: [K; 4] = std::array::from_fn(|j| gv[j] + t[4 * i + j]);
        absorb_ks(tr, label::SC, &m);
        rounds[i] = m;
        let ri: K = tr.chal(label::SC_R).k();
        r.push(ri);
        let lam = lagrange_at(&xs5, ri);
        chat = lam[0] * (chat - gv[0]) + (1..5).fold(K::ZERO, |a, j| a + lam[j] * gv[j - 1]);
        for b in tab.iter_mut() {
            *b = (0..half).map(|p| b[2 * p] + ri * (b[2 * p + 1] - b[2 * p])).collect();
        }
    }
    let [vs, va, vb, ve] = [0, 1, 2, 3].map(|k| tab[k][0]);
    let (sq, pq) = (vs * vs, va * vb);
    let claims = [vs + t[56], va + t[57], vb + t[58], ve + t[59], sq + t[60], pq + t[61]];
    absorb_ks(tr, label::CLAIMS, &claims);
    let eps = eq_point(&gamma, &r);
    let psi1 = [vs, va, eps * sq];
    let psi2 = [vs, vb, vs];
    let psi3 = [sq, pq, chat - eps * pq + eps * ve];
    let p1 = interpolate(&nodes(4), &[psi1[0], psi1[1], psi1[2], t[65]]);
    let p2 = interpolate(&nodes(3), &psi2);
    let p3 = interpolate(&nodes(3), &psi3);
    // n = p1 * p2 - p3, divided by X^3 - 6X^2 + 11X - 6
    let mut n = vec![K::ZERO; 6];
    for (a, &x) in p1.iter().enumerate() {
        for (b, &y) in p2.iter().enumerate() {
            n[a + b] += x * y;
        }
    }
    for (a, &x) in p3.iter().enumerate() {
        n[a] -= x;
    }
    let mut q = [K::ZERO; 3];
    for d in (3..6).rev() {
        let c = n[d];
        q[d - 3] = c;
        n[d - 1] += K::from_u32(6) * c;
        n[d - 2] -= K::from_u32(11) * c;
        n[d - 3] += K::from_u32(6) * c;
    }
    let q_lin: [K; 3] = std::array::from_fn(|j| horner(&q, K::from_u32(j as u32 + 1)) + t[62 + j]);
    absorb_ks(tr, label::LIN_Q, &q_lin);
    let r_lin: K = tr.chal(label::LIN_R).k_not_123();
    let v = horner(&p1, r_lin);
    absorb_ks(tr, label::LIN_V, &[v]);
    TraceMsgs { rounds, claims, q_lin, v }
}

/// Verifier side of spec 3.9 steps 3 to 5 (and the prover's own constraint set).
pub fn ip_constraints<K: Ext>(tr: &mut Transcript, msgs: &TraceMsgs<K>, public: &Public) -> Vec<Constraint<K>> {
    let gamma = derive_gamma::<K>(tr);
    let xs5: Vec<F> = (0..5).map(F::from_u32).collect();
    let (mut r, mut chat) = (Vec::new(), Aff::cst(K::ZERO));
    for (i, m) in msgs.rounds.iter().enumerate() {
        absorb_ks(tr, label::SC, m);
        let ri: K = tr.chal(label::SC_R).k();
        r.push(ri);
        let mut g: Vec<Aff<K>> = vec![Aff::cst(K::ZERO)];
        g.extend((0..4).map(|j| Aff::cst(m[j]) - Aff::var(4 * i + j)));
        g[0] = chat.clone() - g[1].clone();
        let lam = lagrange_at(&xs5, ri);
        chat = g.iter().zip(&lam).fold(Aff::cst(K::ZERO), |a, (gj, &l)| a + gj.scale(l));
    }
    absorb_ks(tr, label::CLAIMS, &msgs.claims);
    absorb_ks(tr, label::LIN_Q, &msgs.q_lin);
    let r_lin: K = tr.chal(label::LIN_R).k_not_123();
    absorb_ks(tr, label::LIN_V, &[msgs.v]);

    let eps = eq_point(&gamma, &r);
    let c = &msgs.claims;
    let hat = |m: K, k: usize| Aff::cst(m) - Aff::var(k);
    let (s, a, b, e, sq, pq) =
        (hat(c[0], 56), hat(c[1], 57), hat(c[2], 58), hat(c[3], 59), hat(c[4], 60), hat(c[5], 61));
    let psi1 = [s.clone(), a, sq.scale(eps)];
    let psi2 = [s.clone(), b, s];
    let psi3 = [sq, pq.clone(), chat - pq.scale(eps) + e.scale(eps)];
    let lam = lagrange_at(&nodes(4), r_lin);
    let lam3 = lagrange_at(&nodes(3), r_lin);
    let lin = |ls: &[K], ps: &[Aff<K>]| ls.iter().zip(ps).fold(Aff::cst(K::ZERO), |a, (&l, p)| a + p.scale(l));
    let big1 = lin(&lam, &psi1) + Aff::var(65).scale(lam[3]);
    let big2 = lin(&lam3, &psi2);
    let big3 = lin(&lam3, &psi3);
    let q4: Vec<Aff<K>> = (0..3).map(|j| Aff::cst(msgs.q_lin[j]) - Aff::var(62 + j)).collect();
    let big4 = lin(&lam3, &q4);
    let z = (1..=3).fold(K::ONE, |a, i| a * (r_lin - K::from_u32(i)));
    let l2 = big2.scale(msgs.v) - big3 - big4.scale(z);

    // E1..E4
    let enc = encoding();
    let eq = eq_table(&r);
    let mut out = Vec::with_capacity(58);
    let evals = [(&enc.a_s, 56, c[0]), (&enc.a_q, 57, c[1]), (&enc.b_q, 58, c[2]), (&enc.e_m, 59, c[3])];
    for (rows, k, m) in evals {
        let mut alpha = vec![K::ZERO; OMEGA];
        let mut kappa = K::ZERO;
        for (x, row) in rows.iter().enumerate() {
            kappa += eq[x] * K::from(row.c);
            for &(i, co) in &row.terms {
                alpha[i as usize] += eq[x] * K::from(co);
            }
        }
        let mut coeffs: Vec<(usize, K)> =
            alpha.into_iter().enumerate().filter(|(_, x)| *x != K::ZERO).collect();
        coeffs.extend(Aff::var(k).coords());
        out.push(Constraint { coeffs, rhs: m - kappa });
    }
    for (form, rhs) in [(big1, msgs.v), (l2, K::ZERO)] {
        out.push(Constraint { coeffs: form.coords(), rhs: rhs - form.c });
    }
    for d in direct_constraints(public) {
        let coeffs = d.terms.iter().map(|&(i, c)| (i as usize, K::from(c))).collect();
        out.push(Constraint { coeffs, rhs: K::from(d.rhs) });
    }
    out
}
