//! Test instrument (d1-zk-test): the honest-verifier simulator of spec 7.1 and 7.2 for the
//! interactive protocol, with the verifier's challenges supplied (`transcript::Supplied`).
//!
//! `simulate` takes the public statement, the parameter set, the challenges and a generator. It takes
//! no witness, and this module uses no witness type and no prover state: every value below is a
//! uniform draw or is computed from public values, the challenges and earlier simulated values.
use crate::decs::{leaf_digest, r_poly_hash, unopened_set};
use crate::field::{Ext, F, coset_point, dom_point, lagrange_at, rand_f};
use crate::lcs::abar;
use crate::merkle::Tree;
use crate::params::{ELL, M_LCS, Params, TAU_PRIME};
use crate::poly::{eval, interpolate};
use crate::proof::{Fixed, parse_fixed, serialize, trace_elems};
use crate::sumcheck::{TraceMsgs, ip_constraints};
use crate::transcript::{Stream, Supplied, Transcript, label, with_supplied_challenges};
use p3_field::{Field, PrimeCharacteristicRing};
use rand::{CryptoRng, Rng};
use sidecar::tx::Public;

/// What the simulator draws uniformly (the rows of spec 7.1 that say "uniform").
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Draws<K: Ext> {
    /// Rows 3 to 6: the 66 trace messages in proof order (one-time pads; v hidden by u_4).
    pub trace: Vec<K>,
    /// Row 7: coefficients 1..=dQ of Q. Coefficient 0 is determined by the public sum over Om.
    pub q_free: Vec<K>,
    /// Row 8a: P_i(e_j), [j in E][i < n].
    pub p_e: Vec<Vec<F>>,
    /// Row 8b: M_{a,2}(e_j), [j in E][a < eta].
    pub m2_e: Vec<Vec<F>>,
    /// Row 10: R_k(e_j), [j in S][k < eta_decs].
    pub r_s: Vec<Vec<F>>,
    /// R_k(e_j), [j in E][k < eta_decs]: not sent; with rows 8a, 8b it determines row 9 (R uniform).
    pub r_e: Vec<Vec<F>>,
    /// Row 11: rho_j, j in E.
    pub tapes: Vec<Vec<u8>>,
    /// Digests of the N - s' unopened leaves, by increasing index (rows 1 and 12: hash values).
    pub hidden_leaves: Vec<Vec<u8>>,
}

impl<K: Ext> Draws<K> {
    /// The field values among the draws, as F coordinates: trace, q_free, p_e, m2_e, r_s, r_e.
    pub fn field_values(&self) -> Vec<F> {
        let mut v = Vec::new();
        self.trace.iter().chain(&self.q_free).for_each(|x| v.extend_from_slice(x.coords()));
        self.p_e.iter().chain(&self.m2_e).chain(&self.r_s).chain(&self.r_e).for_each(|r| v.extend_from_slice(r));
        v
    }
}

/// Fresh uniform challenge streams for every challenge of spec 4.2 (each long enough for its sampling rule).
pub fn random_challenges<R: Rng>(p: &Params, eta: usize, rng: &mut R) -> Supplied {
    let mut m = Supplied::new();
    let mut put = |l: u8, i: u32, words: usize| {
        let mut b = vec![0u8; 4 * (2 * words + 64)];
        rng.fill_bytes(&mut b);
        m.insert((l, i), b);
    };
    put(label::GAMMA, 0, p.eta_decs * p.n_tot());
    put(label::ZC, 0, ELL * eta);
    for i in 0..ELL as u32 {
        put(label::SC_R, i, eta);
    }
    put(label::LIN_R, 0, 4 * eta);
    put(label::LCS_GAMMA, 0, M_LCS * eta);
    put(label::OPEN, 0, 8 * p.s_prime);
    m
}

fn stream(ch: &Supplied, l: u8) -> Stream {
    Stream::from_bytes(ch[&(l, 0)].clone())
}

/// Gamma (DECS), gamma_lcs and E, decoded from the supplied streams by the rules of spec 4.3.
pub fn decode<K: Ext>(p: &Params, ch: &Supplied) -> (Vec<F>, Vec<K>, Vec<usize>) {
    let mut g = stream(ch, label::GAMMA);
    let decs_gamma = (0..p.eta_decs * p.n_tot()).map(|_| g.f()).collect();
    let mut g = stream(ch, label::LCS_GAMMA);
    let gammas = (0..M_LCS).map(|_| g.k()).collect();
    let e = stream(ch, label::OPEN).leaf_set(p.n_leaves(), p.s_prime);
    (decs_gamma, gammas, e)
}

/// The simulator. No witness in the signature, and none reachable from it.
pub fn simulate<K: Ext, R: Rng + CryptoRng>(public: &Public, p: &Params, ch: &Supplied, rng: &mut R) -> Vec<u8> {
    let (n, sp) = (p.n, p.s_prime);
    let k = |rng: &mut R| K::from_coords(&(0..K::ETA).map(|_| rand_f(rng)).collect::<Vec<F>>());
    let fs = |rng: &mut R, c: usize| (0..c).map(|_| rand_f(rng)).collect::<Vec<F>>();
    let bytes = |rng: &mut R, c: usize| {
        let mut b = vec![0u8; c];
        rng.fill_bytes(&mut b);
        b
    };
    let d = Draws {
        trace: (0..TAU_PRIME).map(|_| k(rng)).collect(),
        q_free: (0..p.d_q()).map(|_| k(rng)).collect(),
        p_e: (0..sp).map(|_| fs(rng, n)).collect(),
        m2_e: (0..sp).map(|_| fs(rng, K::ETA)).collect(),
        r_s: (0..p.s).map(|_| fs(rng, p.eta_decs)).collect(),
        r_e: (0..sp).map(|_| fs(rng, p.eta_decs)).collect(),
        tapes: (0..sp).map(|_| bytes(rng, p.lambda.tape_len())).collect(),
        hidden_leaves: (0..p.n_leaves() - sp).map(|_| bytes(rng, p.lambda.digest_len())).collect(),
    };
    simulate_from(public, p, ch, &d)
}

/// The simulator with its uniform draws given (T2 replay). Builds the determined values of spec 7.1.
pub fn simulate_from<K: Ext>(public: &Public, p: &Params, ch: &Supplied, d: &Draws<K>) -> Vec<u8> {
    let (n, nt, ed, s) = (p.n, p.n_tot(), p.eta_decs, p.s);
    let (decs_gamma, gammas, e) = decode::<K>(p, ch);
    let t = &d.trace;
    let msgs = TraceMsgs {
        rounds: std::array::from_fn(|i| std::array::from_fn(|j| t[4 * i + j])),
        claims: std::array::from_fn(|j| t[56 + j]),
        q_lin: std::array::from_fn(|j| t[62 + j]),
        v: t[65],
    };
    // The verifier's 58 constraints: public values, challenges and the simulated trace messages.
    let constraints = with_supplied_challenges(ch, || ip_constraints(&mut Transcript::init(p, public), &msgs, public));
    // Row 7: Q uniform among polynomials of degree <= dQ with the public sum over Om.
    let om: Vec<F> = (0..s).map(coset_point).collect();
    let target = gammas.iter().zip(&constraints).fold(K::ZERO, |a, (g, c)| a + *g * c.rhs);
    let mut q = vec![K::ZERO];
    q.extend_from_slice(&d.q_free);
    let rest = om.iter().fold(K::ZERO, |a, &x| a + eval(&q, x));
    q[0] = (target - rest) * K::from(F::from_usize(s).inverse());
    // Row 8b: M(z) = Q(z) - sum_i Abar_i(z) P_i(z); M_{a,1}(z) = M_a(z) - z^s M_{a,2}(z).
    let ab = abar(p, &gammas, &constraints).expect("constraint position >= vec_len");
    let rows_at_e: Vec<Vec<F>> = e
        .iter()
        .enumerate()
        .map(|(x, &j)| {
            let z = dom_point(p.log_n, j);
            let lz = lagrange_at(&om, K::from(z));
            let zs = z.exp_u64(s as u64);
            let mut m = eval(&q, z);
            for i in 0..n {
                let abz = ab[i * s..(i + 1) * s].iter().zip(&lz).fold(K::ZERO, |a, (&c, &l)| a + c * l);
                m -= abz * d.p_e[x][i];
            }
            let mut row = d.p_e[x].clone();
            for a in 0..K::ETA {
                row.push(m.coords()[a] - zs * d.m2_e[x][a]);
                row.push(d.m2_e[x][a]);
            }
            row
        })
        .collect();
    // Row 9: Md_k(e_j) = R_k(e_j) - sum_i Gamma[k][i] P+_i(e_j).
    let md_at_e: Vec<Vec<F>> = (0..e.len())
        .map(|x| {
            (0..ed)
                .map(|k| decs_gamma[k * nt..(k + 1) * nt].iter().zip(&rows_at_e[x]).fold(d.r_e[x][k], |a, (&g, &v)| a - g * v))
                .collect()
        })
        .collect();
    // Row 2: h_R of R interpolated through its values on E and S.
    let sset = unopened_set(p, &e);
    let xs: Vec<F> = e.iter().chain(&sset).map(|&j| dom_point(p.log_n, j)).collect();
    let rs: Vec<Vec<F>> = (0..ed)
        .map(|k| interpolate(&xs, &d.r_e.iter().chain(&d.r_s).map(|r| r[k]).collect::<Vec<F>>()))
        .collect();
    let h_r = r_poly_hash(p.lambda, &rs);
    // Rows 1 and 12: opened leaves from the simulated values, unopened leaves drawn.
    let mut hidden = d.hidden_leaves.iter();
    let leaves: Vec<Vec<u8>> = (0..p.n_leaves())
        .map(|j| match e.iter().position(|&x| x == j) {
            Some(x) => leaf_digest(p.lambda, j, &rows_at_e[x], &md_at_e[x], &d.tapes[x]),
            None => hidden.next().expect("too few hidden leaves").clone(),
        })
        .collect();
    let tree = Tree::build(p.lambda, leaves);
    let fixed = Fixed {
        root: tree.root().to_vec(),
        h_r,
        msgs,
        q,
        rows_at_e,
        md_at_e,
        r_at_s: d.r_s.clone(),
        tapes: d.tapes.clone(),
    };
    serialize(&fixed, &tree.open(&e))
}

/// T2: the values `simulate` would draw, read off a proof made with the challenges `ch`.
/// `hidden_leaves` is left empty (the unopened leaf digests are not in the proof).
pub fn read_off<K: Ext>(p: &Params, ch: &Supplied, proof: &[u8]) -> Draws<K> {
    let (f, _) = parse_fixed::<K>(p, proof).expect("proof does not parse");
    let (decs_gamma, _, _) = decode::<K>(p, ch);
    let (n, nt, ed) = (p.n, p.n_tot(), p.eta_decs);
    let r_e = f
        .rows_at_e
        .iter()
        .zip(&f.md_at_e)
        .map(|(row, md)| {
            (0..ed).map(|k| decs_gamma[k * nt..(k + 1) * nt].iter().zip(row).fold(md[k], |a, (&g, &v)| a + g * v)).collect()
        })
        .collect();
    Draws {
        trace: trace_elems(&f.msgs).copied().collect(),
        q_free: f.q[1..].to_vec(),
        p_e: f.rows_at_e.iter().map(|r| r[..n].to_vec()).collect(),
        m2_e: f.rows_at_e.iter().map(|r| (0..K::ETA).map(|a| r[n + 2 * a + 1]).collect()).collect(),
        r_s: f.r_at_s,
        r_e,
        tapes: f.tapes,
        hidden_leaves: Vec::new(),
    }
}
