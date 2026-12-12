// Adapted from prototype/smallwood/src/decs.rs (D1, commit be5f685). Changes: values in I, points
// elem(j) (spec 1.5); `ParamSet` and `Variant` instead of `Params` and `Lambda`; digests are
// `[u8; 32]` and tapes `[u8; 16]`, so most length checks vanish; no `validate` call (the verifier
// gets a `ParamSet` made by `ParamSet::new`); I elements are drawn from 2 uniform bytes.
//! DECS: degree-enforcing commitment over I (spec 3.2, Figure 4).
use crate::field::{I, rand_i_vec, ser_i};
use crate::hash::{TAG_LEAF, TAG_RPOLY, h};
use crate::merkle::{Digest, Tree, root_from};
use crate::params::{ParamSet, Proto};
use crate::poly::{dom_point, eval_on_dom, interpolate};
use rand::{CryptoRng, Rng};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecsOpening {
    /// [j in E][k < eta_decs]
    pub md_at_e: Vec<Vec<I>>,
    /// [j in S][k < eta_decs]
    pub r_at_s: Vec<Vec<I>>,
    pub tapes: Vec<[u8; 16]>,
    pub siblings: Vec<Digest>,
}

pub struct DecsProver {
    ps: ParamSet,
    rows: Vec<Vec<I>>,
    md: Vec<Vec<I>>,
    /// [leaf][i < n_tot]
    p_at: Vec<Vec<I>>,
    /// [leaf][k < eta_decs]
    md_at: Vec<Vec<I>>,
    tapes: Vec<[u8; 16]>,
    tree: Tree,
    gamma: Option<Vec<I>>,
}

/// u_j = H(LEAF, ser(P+ values) || ser(Md values) || u32le(j) || tape) (spec 3.2 step 2).
pub fn leaf_digest(v: impl Into<Proto>, j: usize, p_vals: &[I], md_vals: &[I], tape: &[u8; 16]) -> Digest {
    let mut data = Vec::with_capacity(2 * (p_vals.len() + md_vals.len()) + 4 + 16);
    p_vals.iter().chain(md_vals).for_each(|&x| ser_i(x, &mut data));
    data.extend_from_slice(&(j as u32).to_le_bytes());
    data.extend_from_slice(tape);
    h(v, TAG_LEAF, &[&data])
}

/// h_R = H(RPOLY, ser of the coefficient vectors R_0, R_1, ... in order) (spec 3.2 step 5).
pub fn r_poly_hash(v: impl Into<Proto>, rs: &[Vec<I>]) -> Digest {
    let mut data = Vec::new();
    rs.iter().flatten().for_each(|&x| ser_i(x, &mut data));
    h(v, TAG_RPOLY, &[&data])
}

/// S: the s smallest indices in [0, N) not in E (fewer if N - |E| < s; out-of-range entries of E are ignored).
pub fn unopened_set(ps: &ParamSet, e: &[usize]) -> Vec<usize> {
    let mut in_e = vec![false; ps.n_leaves];
    e.iter().filter(|&&j| j < ps.n_leaves).for_each(|&j| in_e[j] = true);
    (0..ps.n_leaves).filter(|&j| !in_e[j]).take(ps.s).collect()
}

/// |E| = s', strictly increasing, last < N.
pub fn e_shape_ok(ps: &ParamSet, e: &[usize]) -> bool {
    e.len() == ps.s_prime && e.windows(2).all(|w| w[0] < w[1]) && e.last().is_some_and(|&j| j < ps.n_leaves)
}

impl DecsProver {
    /// `rows`: n_tot coefficient vectors, lowest degree first. Degrees are not checked.
    pub fn commit<R: Rng + CryptoRng>(ps: &ParamSet, rows: &[Vec<I>], rng: &mut R) -> DecsProver {
        assert_eq!(rows.len(), ps.n_tot());
        let (n, d) = (ps.n_leaves, ps.d_p());
        let md: Vec<Vec<I>> = (0..ps.eta_decs)
            .map(|_| rand_i_vec(rng, d + 1))
            .collect();
        let tapes: Vec<[u8; 16]> = (0..n)
            .map(|_| {
                let mut t = [0u8; 16];
                rng.fill_bytes(&mut t);
                t
            })
            .collect();
        let row_ev: Vec<Vec<I>> = rows.iter().map(|r| eval_on_dom(r, n)).collect();
        let md_ev: Vec<Vec<I>> = md.iter().map(|r| eval_on_dom(r, n)).collect();
        let p_at: Vec<Vec<I>> = (0..n).map(|j| row_ev.iter().map(|r| r[j]).collect()).collect();
        let md_at: Vec<Vec<I>> = (0..n).map(|j| md_ev.iter().map(|r| r[j]).collect()).collect();
        let leaves = (0..n).map(|j| leaf_digest(ps.proto, j, &p_at[j], &md_at[j], &tapes[j])).collect();
        DecsProver {
            ps: ps.clone(),
            rows: rows.to_vec(),
            md,
            p_at,
            md_at,
            tapes,
            tree: Tree::build(ps.proto, leaves),
            gamma: None,
        }
    }

    pub fn root(&self) -> Digest {
        self.tree.root()
    }

    /// h_R for gamma (eta_decs * n_tot, row-major: Gamma[k][i] = gamma[k * n_tot + i]). Must be called before `open`.
    pub fn h_r(&mut self, gamma: &[I]) -> Digest {
        let (nt, d) = (self.ps.n_tot(), self.ps.d_p());
        assert_eq!(gamma.len(), self.ps.eta_decs * nt);
        let rs: Vec<Vec<I>> = (0..self.ps.eta_decs)
            .map(|k| {
                let mut r = self.md[k].clone();
                for (i, row) in self.rows.iter().enumerate() {
                    if row.len() > r.len() {
                        r.resize(row.len(), I::ZERO);
                    }
                    for (c, &x) in r.iter_mut().zip(row) {
                        *c += gamma[k * nt + i] * x;
                    }
                }
                r.resize(d + 1, I::ZERO); // a row above degree d is cut off; the verifier then rejects
                r
            })
            .collect();
        self.gamma = Some(gamma.to_vec());
        r_poly_hash(self.ps.proto, &rs)
    }

    /// P+_i(e_leaf), i < n_tot.
    pub fn row_values(&self, leaf: usize) -> Vec<I> {
        self.p_at[leaf].clone()
    }

    /// `e`: strictly increasing, below N.
    pub fn open(&self, e: &[usize]) -> DecsOpening {
        let gamma = self.gamma.as_ref().expect("h_r must be called before open");
        let nt = self.ps.n_tot();
        let r_at_s = unopened_set(&self.ps, e)
            .into_iter()
            .map(|j| {
                (0..self.ps.eta_decs)
                    .map(|k| {
                        let g = &gamma[k * nt..(k + 1) * nt];
                        g.iter().zip(&self.p_at[j]).fold(self.md_at[j][k], |a, (&g, &p)| a + g * p)
                    })
                    .collect()
            })
            .collect();
        DecsOpening {
            md_at_e: e.iter().map(|&j| self.md_at[j].clone()).collect(),
            r_at_s,
            tapes: e.iter().map(|&j| self.tapes[j]).collect(),
            siblings: self.tree.open(e),
        }
    }
}

/// Verifier. Returns false, never panics, on any input.
pub fn decs_verify(
    ps: &ParamSet,
    root: &Digest,
    gamma: &[I],
    h_r: &Digest,
    e: &[usize],
    row_values: &[Vec<I>],
    op: &DecsOpening,
) -> bool {
    let (nt, ed, sp, s, n) = (ps.n_tot(), ps.eta_decs, ps.s_prime, ps.s, ps.n_leaves);
    // Shapes first.
    if gamma.len() != ed * nt
        || !e_shape_ok(ps, e)
        || n < s + sp
        || row_values.len() != sp
        || row_values.iter().any(|r| r.len() != nt)
        || op.md_at_e.len() != sp
        || op.md_at_e.iter().any(|r| r.len() != ed)
        || op.r_at_s.len() != s
        || op.r_at_s.iter().any(|r| r.len() != ed)
        || op.tapes.len() != sp
    {
        return false;
    }
    let sset = unopened_set(ps, e);
    // R_k on E from the claimed values, on S from the opening; interpolate; hash.
    let xs: Vec<I> = e.iter().chain(&sset).map(|&j| dom_point(j)).collect();
    let rs: Vec<Vec<I>> = (0..ed)
        .map(|k| {
            let g = &gamma[k * nt..(k + 1) * nt];
            let ys: Vec<I> = (0..sp)
                .map(|a| g.iter().zip(&row_values[a]).fold(op.md_at_e[a][k], |acc, (&g, &p)| acc + g * p))
                .chain((0..s).map(|a| op.r_at_s[a][k]))
                .collect();
            interpolate(&xs, &ys)
        })
        .collect();
    if r_poly_hash(ps.proto, &rs) != *h_r {
        return false;
    }
    // Leaves and paths.
    let leaves: Vec<Digest> =
        (0..sp).map(|a| leaf_digest(ps.proto, e[a], &row_values[a], &op.md_at_e[a], &op.tapes[a])).collect();
    root_from(ps.proto, ps.log_leaves(), e, &leaves, &op.siblings).is_some_and(|r| r == *root)
}
