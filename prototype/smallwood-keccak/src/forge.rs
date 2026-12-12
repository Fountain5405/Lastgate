//! A test instrument that makes proofs of false statements at toy parameters (spec 8): the cheating
//! prover of 8.2 and the toy parameters of 8.1.
use crate::field::{Ext, I, K};
use crate::layout::{Public, Witness, statement};
use crate::params::{ParamSet, Variant};
use crate::poly::{dom_point, eval, om_point};
use crate::prover::{Committed, finish_TEST_ONLY};
use crate::tx_ref::{TxPublic, TxWitness, kat_tx};

/// Index of the RS constraint among the four (E_fin, RS, L1, L2; spec 3.11).
const RS: usize = 1;

/// z-free, n = 1, phi = 12, N = 1024, s = 32, s' = 2, eta_decs = 22 (spec 8.1).
pub fn toy_params() -> ParamSet {
    ParamSet::forced_TEST_ONLY(Variant::ZFree, 1, 12, 1024, 32, 2, 22).expect("toy parameters")
}

/// (pub, pub*, witness): the KAT instance of C.2, the same with bit 0 of y1_0 flipped, and x = 0 (8.2 step 1).
pub fn toy_statement() -> (Public, Public, Witness) {
    let (public, w) = statement(&[[0; 4]], &[[0; 21]]);
    let mut bad = public.clone();
    bad.y1[0][0] ^= 1;
    (public, bad, w)
}

/// phi = 4, N = 1024, s = 32, s' = 2, eta_decs = 22 (D3b spec 8.1).
pub fn toy_tx_params() -> ParamSet {
    ParamSet::forced_tx_TEST_ONLY(4, 1024, 32, 2, 22).expect("toy transaction parameters")
}

/// (KAT public, pub* = bit 0 of out_rec[0] flipped, KAT witness). The forger's prover runs on pub* with the true
/// witness, the reference check skipped; RS is then the only false constraint (8.1).
pub fn toy_tx_statement() -> (TxPublic, TxPublic, TxWitness) {
    let (public, w) = kat_tx();
    let mut bad = public.clone();
    bad.out_rec[0][0] ^= 1;
    (public, bad, w)
}

pub struct Attempt {
    pub success: bool,
    pub proof: Vec<u8>,
}

/// The cheating prover of 8.2 steps 3 and 4, holding a commitment made on pub*.
pub struct Forger<E: Ext = K> {
    c: Committed<E>,
    delta: E,
    gamma_rs: E,
}

impl<E: Ext> Forger<E> {
    pub fn new(c: Committed<E>) -> Forger<E> {
        let k = &c.constraints()[RS];
        let delta = k.rhs + k.lhs(c.u());
        let gamma_rs = c.gammas()[RS];
        Forger { c, delta, gamma_rs }
    }

    /// Indices k < 4 with <a_k, u> != b_k.
    pub fn false_constraints(&self) -> Vec<usize> {
        let u = self.c.u();
        (0..4)
            .filter(|&k| {
                let c = &self.c.constraints()[k];
                c.lhs(u) != c.rhs
            })
            .collect()
    }

    /// Attempt `a < 16` (8.2): R = {e_{(t + i) mod N} : i < d_Q} (65 points), t = 64 a, plus 1 while the sum over Om is zero.
    /// The roots lie in I, so prod_{e in R} (X + e) has coefficients in I and c = kappa_c prod is a K-vector times I-scalars.
    pub fn attempt(&self, a: usize) -> Attempt {
        assert!(a < 16);
        let ps = self.c.params();
        let (n, dq) = (ps.n_leaves, ps.d_q());
        let om: Vec<I> = (0..ps.s).map(|j| om_point(n, j)).collect();
        let mut t = 64 * a;
        let (r, prod, sum) = loop {
            let r: Vec<usize> = (0..dq).map(|i| (t + i) % n).collect();
            let prod = r.iter().fold(vec![I::ONE], |p, &e| {
                let e = dom_point(e);
                (0..=p.len()).map(|i| p.get(i.wrapping_sub(1)).copied().unwrap_or(I::ZERO) + p.get(i).map_or(I::ZERO, |&c| c * e)).collect()
            });
            let sum = om.iter().fold(I::ZERO, |s, &x| s + eval(&prod, x));
            if sum != I::ZERO {
                break (r, prod, sum);
            }
            t += 1;
        };
        let kappa = <E as Ext>::mul_i(self.gamma_rs * self.delta, sum.inv().expect("nonzero"));
        let mut q = self.c.q();
        for (qi, &p) in q.iter_mut().zip(&prod) {
            *qi += <E as Ext>::mul_i(kappa, p);
        }
        let (proof, e) = finish_TEST_ONLY(&self.c, &q);
        Attempt { success: e.iter().all(|j| r.contains(j)), proof }
    }

    /// The proof with c = 0, the honest Q on the false statement.
    pub fn control(&self) -> Vec<u8> {
        finish_TEST_ONLY(&self.c, &self.c.q()).0
    }
}
