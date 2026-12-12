//! Test instrument: a deliberately cheating prover (spec 8.2). At toy parameters (s' = 2) it
//! produces accepted proofs of a false statement at a predictable rate. Not part of the protocol.
use crate::field::{Ext, F, dom_point};
use crate::poly::eval;
use crate::prover::{Committed, finish_for_tests};
use p3_field::{Field, PrimeCharacteristicRing};
use rand::Rng;

pub struct Attempt {
    pub success: bool,
    pub proof: Vec<u8>,
}

/// The honest Qhat and Delta of spec 8.2 step 3, computed once per commitment.
pub struct Forger<'a, K: Ext> {
    c: &'a Committed<K>,
    qhat: Vec<K>,
    delta: K,
}

impl<'a, K: Ext> Forger<'a, K> {
    pub fn new(c: &'a Committed<K>) -> Self {
        let st = &c.0;
        let qhat = st.lcs.q(&st.gammas, &st.constraints);
        let sum_q = (0..st.params.s).fold(K::ZERO, |a, j| a + eval(&qhat, crate::field::coset_point(j)));
        let target = st.gammas.iter().zip(&st.constraints).fold(K::ZERO, |a, (g, k)| a + *g * k.rhs);
        Forger { c, qhat, delta: sum_q - target }
    }

    /// Delta of spec 8.2 step 3 (nonzero for a false statement).
    pub fn delta(&self) -> K {
        self.delta
    }

    /// One attempt of spec 8.2 steps 4 to 7 with a fresh random Z.
    pub fn attempt<R: Rng>(&self, rng: &mut R) -> Attempt {
        let p = &self.c.0.params;
        let (n, dq) = (p.n_leaves(), p.d_q());
        let (z, v, sigma) = loop {
            let mut z: Vec<usize> = Vec::with_capacity(dq);
            while z.len() < dq {
                let j = rng.next_u32() as usize & (n - 1);
                if !z.contains(&j) {
                    z.push(j);
                }
            }
            let mut v = vec![F::ONE];
            for &j in &z {
                let e = dom_point(p.log_n, j);
                let mut nv = vec![F::ZERO; v.len() + 1];
                for (i, &c) in v.iter().enumerate() {
                    nv[i + 1] += c;
                    nv[i] -= c * e;
                }
                v = nv;
            }
            let sigma = (0..p.s).fold(F::ZERO, |a, j| a + eval(&v, crate::field::coset_point(j)));
            if sigma != F::ZERO {
                break (z, v, sigma);
            }
        };
        let scale = self.delta * K::from(sigma.inverse());
        let mut q = self.qhat.clone();
        for (qi, &vi) in q.iter_mut().zip(&v) {
            *qi -= scale * K::from(vi);
        }
        let (proof, e) = finish_for_tests(self.c, &q);
        Attempt { success: e.iter().all(|j| z.contains(j)), proof }
    }
}

/// One attempt of spec 8.2 steps 4 to 7 on an existing commitment, with a fresh random Z.
pub fn attempt<K: Ext, R: Rng>(c: &Committed<K>, rng: &mut R) -> Attempt {
    Forger::new(c).attempt(rng)
}
