//! DECS: degree-enforcing commitment (spec 3.2, Figure 4).
use crate::field::{F, dom_point, rand_f, ser_f};
use crate::hash::{TAG_LEAF, TAG_RPOLY, h};
use crate::merkle::{Tree, root_from};
use crate::params::{Lambda, Params};
use crate::poly::{eval_on_dom, interpolate};
use p3_field::PrimeCharacteristicRing;
use rand::{CryptoRng, Rng};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecsOpening {
    /// [j in E][k < eta_decs]
    pub md_at_e: Vec<Vec<F>>,
    /// [j in S][k < eta_decs]
    pub r_at_s: Vec<Vec<F>>,
    pub tapes: Vec<Vec<u8>>,
    pub siblings: Vec<Vec<u8>>,
}

pub struct DecsProver {
    params: Params,
    rows: Vec<Vec<F>>,
    md: Vec<Vec<F>>,
    /// [leaf][i < n_tot]
    p_at: Vec<Vec<F>>,
    /// [leaf][k < eta_decs]
    md_at: Vec<Vec<F>>,
    tapes: Vec<Vec<u8>>,
    tree: Tree,
    gamma: Option<Vec<F>>,
}

/// u_j = H(LEAF, ser(P+ values) || ser(Md values) || u32le(j) || tape) (spec 3.2 step 2).
pub fn leaf_digest(lambda: Lambda, j: usize, p_vals: &[F], md_vals: &[F], tape: &[u8]) -> Vec<u8> {
    let mut data = Vec::with_capacity(4 * (p_vals.len() + md_vals.len() + 1) + tape.len());
    p_vals.iter().chain(md_vals).for_each(|&x| ser_f(x, &mut data));
    data.extend_from_slice(&(j as u32).to_le_bytes());
    data.extend_from_slice(tape);
    h(lambda, TAG_LEAF, &[&data])
}

/// h_R = H(RPOLY, ser of the coefficient vectors R_0, R_1, ... in order) (spec 3.2 step 5).
pub fn r_poly_hash(lambda: Lambda, rs: &[Vec<F>]) -> Vec<u8> {
    let mut data = Vec::new();
    rs.iter().flatten().for_each(|&x| ser_f(x, &mut data));
    h(lambda, TAG_RPOLY, &[&data])
}

/// S: the s smallest indices in [0, N) not in E (fewer if N - |E| < s; out-of-range entries of E are ignored).
pub fn unopened_set(params: &Params, e: &[usize]) -> Vec<usize> {
    let n = params.n_leaves();
    let mut in_e = vec![false; n];
    e.iter().filter(|&&j| j < n).for_each(|&j| in_e[j] = true);
    (0..n).filter(|&j| !in_e[j]).take(params.s).collect()
}

impl DecsProver {
    /// `rows`: n_tot coefficient vectors, lowest degree first. Degrees are not checked.
    pub fn commit<R: Rng + CryptoRng>(params: &Params, rows: &[Vec<F>], rng: &mut R) -> DecsProver {
        assert_eq!(rows.len(), params.n_tot());
        let (n, d) = (params.n_leaves(), params.d_p());
        let md: Vec<Vec<F>> =
            (0..params.eta_decs).map(|_| (0..=d).map(|_| rand_f(rng)).collect()).collect();
        let tapes: Vec<Vec<u8>> = (0..n)
            .map(|_| {
                let mut t = vec![0u8; params.lambda.tape_len()];
                rng.fill_bytes(&mut t);
                t
            })
            .collect();
        let row_ev: Vec<Vec<F>> = rows.iter().map(|r| eval_on_dom(r, params.log_n)).collect();
        let md_ev: Vec<Vec<F>> = md.iter().map(|r| eval_on_dom(r, params.log_n)).collect();
        let p_at: Vec<Vec<F>> = (0..n).map(|j| row_ev.iter().map(|r| r[j]).collect()).collect();
        let md_at: Vec<Vec<F>> = (0..n).map(|j| md_ev.iter().map(|r| r[j]).collect()).collect();
        let leaves = (0..n).map(|j| leaf_digest(params.lambda, j, &p_at[j], &md_at[j], &tapes[j])).collect();
        DecsProver {
            params: params.clone(),
            rows: rows.to_vec(),
            md,
            p_at,
            md_at,
            tapes,
            tree: Tree::build(params.lambda, leaves),
            gamma: None,
        }
    }

    pub fn root(&self) -> &[u8] {
        self.tree.root()
    }

    /// h_R for gamma (eta_decs * n_tot, row-major). Must be called before `open`.
    pub fn h_r(&mut self, gamma: &[F]) -> Vec<u8> {
        let (nt, d) = (self.params.n_tot(), self.params.d_p());
        assert_eq!(gamma.len(), self.params.eta_decs * nt);
        let rs: Vec<Vec<F>> = (0..self.params.eta_decs)
            .map(|k| {
                let mut r = self.md[k].clone();
                for (i, row) in self.rows.iter().enumerate() {
                    for (c, &x) in r.iter_mut().zip(row) {
                        *c += gamma[k * nt + i] * x;
                    }
                }
                r.resize(d + 1, F::ZERO); // a row above degree d is cut off; the verifier then rejects
                r
            })
            .collect();
        self.gamma = Some(gamma.to_vec());
        r_poly_hash(self.params.lambda, &rs)
    }

    /// P+_i(e_leaf), i < n_tot.
    pub fn row_values(&self, leaf: usize) -> Vec<F> {
        self.p_at[leaf].clone()
    }

    /// `e`: strictly increasing, below N.
    pub fn open(&self, e: &[usize]) -> DecsOpening {
        let gamma = self.gamma.as_ref().expect("h_r must be called before open");
        let nt = self.params.n_tot();
        let r_at_s = unopened_set(&self.params, e)
            .into_iter()
            .map(|j| {
                (0..self.params.eta_decs)
                    .map(|k| {
                        let row = &gamma[k * nt..(k + 1) * nt];
                        row.iter().zip(&self.p_at[j]).fold(self.md_at[j][k], |a, (&g, &p)| a + g * p)
                    })
                    .collect()
            })
            .collect();
        DecsOpening {
            md_at_e: e.iter().map(|&j| self.md_at[j].clone()).collect(),
            r_at_s,
            tapes: e.iter().map(|&j| self.tapes[j].clone()).collect(),
            siblings: self.tree.open(e),
        }
    }
}

/// Verifier. Returns false, never panics, on any input.
pub fn decs_verify(
    params: &Params,
    root: &[u8],
    gamma: &[F],
    h_r: &[u8],
    e: &[usize],
    row_values: &[Vec<F>],
    opening: &DecsOpening,
) -> bool {
    if params.validate().is_err() {
        return false;
    }
    let (nt, ed, sp, s) = (params.n_tot(), params.eta_decs, params.s_prime, params.s);
    let (n, d, t) = (params.n_leaves(), params.lambda.digest_len(), params.lambda.tape_len());
    // Shapes first.
    if root.len() != d
        || h_r.len() != d
        || gamma.len() != ed * nt
        || e.len() != sp
        || e.windows(2).any(|w| w[0] >= w[1])
        || e.last().is_none_or(|&j| j >= n)
        || n < s + sp
        || row_values.len() != sp
        || row_values.iter().any(|r| r.len() != nt)
        || opening.md_at_e.len() != sp
        || opening.md_at_e.iter().any(|r| r.len() != ed)
        || opening.r_at_s.len() != s
        || opening.r_at_s.iter().any(|r| r.len() != ed)
        || opening.tapes.len() != sp
        || opening.tapes.iter().any(|r| r.len() != t)
    {
        return false;
    }
    let sset = unopened_set(params, e);
    if sset.len() != s {
        return false;
    }
    // Steps 1 and 2: R_k on E from the claimed values, on S from the opening; interpolate; hash.
    let xs: Vec<F> = e.iter().chain(&sset).map(|&j| dom_point(params.log_n, j)).collect();
    let rs: Vec<Vec<F>> = (0..ed)
        .map(|k| {
            let g = &gamma[k * nt..(k + 1) * nt];
            let ys: Vec<F> = (0..sp)
                .map(|a| g.iter().zip(&row_values[a]).fold(opening.md_at_e[a][k], |acc, (&g, &p)| acc + g * p))
                .chain((0..s).map(|a| opening.r_at_s[a][k]))
                .collect();
            interpolate(&xs, &ys)
        })
        .collect();
    if r_poly_hash(params.lambda, &rs) != h_r {
        return false;
    }
    // Step 3: leaves and paths.
    let leaves: Vec<Vec<u8>> = (0..sp)
        .map(|a| leaf_digest(params.lambda, e[a], &row_values[a], &opening.md_at_e[a], &opening.tapes[a]))
        .collect();
    root_from(params.lambda, params.log_n, e, &leaves, &opening.siblings).is_some_and(|r| r == root)
}
