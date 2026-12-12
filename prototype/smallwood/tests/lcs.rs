use p3_field::{Field, PrimeCharacteristicRing};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use smallwood::Lambda;
use smallwood::Params;
use smallwood::field::*;
use smallwood::lcs::*;
use smallwood::poly::eval;
use smallwood::transcript::{Transcript, label};

fn rand_f(rng: &mut StdRng) -> F {
    loop {
        let x = rng.next_u32() & 0x7fff_ffff;
        if x < 2_130_706_433 {
            return F::from_u32(x);
        }
    }
}

fn rand_k<K: Ext>(rng: &mut StdRng) -> K {
    let c: Vec<F> = (0..K::ETA).map(|_| rand_f(rng)).collect();
    K::from_coords(&c)
}

fn small(l: Lambda) -> Params {
    Params::custom(l, 256, 8, 4, 6, 100).unwrap()
}

struct Run<K: Ext> {
    p: Params,
    root: Vec<u8>,
    dg: Vec<F>,
    hr: Vec<u8>,
    gammas: Vec<K>,
    cons: Vec<Constraint<K>>,
    q: Vec<K>,
    e: Vec<usize>,
    op: LcsOpening,
}

impl<K: Ext> Run<K> {
    fn verify(&self) -> bool {
        lcs_verify::<K>(&self.p, &self.root, &self.dg, &self.hr, &self.gammas, &self.cons, &self.q, &self.e, &self.op)
    }
}

fn rhs_of<K: Ext>(u: &[F], coeffs: &[(usize, K)]) -> K {
    coeffs.iter().fold(K::ZERO, |a, &(i, c)| a + c * u[i])
}

fn constraints<K: Ext>(p: &Params, u: &[F], rng: &mut StdRng) -> Vec<Constraint<K>> {
    let mut v = Vec::new();
    for t in 0..5 {
        let coeffs: Vec<(usize, K)> = match t {
            0 | 1 => (0..p.vec_len).map(|i| (i, rand_k(rng))).collect(),
            2 => (0..p.vec_len).step_by(7).map(|i| (i, rand_k(rng))).collect(),
            3 => vec![(p.vec_len - 1, rand_k(rng))],
            _ => vec![(0, rand_k(rng)), (p.vec_len / 2, rand_k(rng))],
        };
        let rhs = rhs_of(u, &coeffs);
        v.push(Constraint { coeffs, rhs });
    }
    v
}

fn run_with<K: Ext>(p: Params, seed: u64, extra: impl FnOnce(&mut Vec<F>, &mut StdRng) -> Vec<Constraint<K>>) -> Run<K> {
    let mut rng = StdRng::seed_from_u64(seed);
    let mut u: Vec<F> = (0..p.vec_len).map(|_| rand_f(&mut rng)).collect();
    let mut cons = constraints::<K>(&p, &u, &mut rng);
    cons.extend(extra(&mut u, &mut rng));
    // `extra` may have rewritten u; recompute right-hand sides.
    for c in cons.iter_mut() {
        c.rhs = rhs_of(&u, &c.coeffs);
    }
    let mut prover = LcsProver::<K>::commit(&p, &u, &mut rng);
    let mut ts = Transcript::init_raw(&p, &[], p.vec_len as u32, 0, 0, cons.len() as u32);
    ts.absorb(label::ROOT, prover.decs().root());
    let mut st = ts.chal(label::GAMMA);
    let dg: Vec<F> = (0..p.eta_decs * p.n_tot()).map(|_| st.f()).collect();
    let hr = prover.decs().h_r(&dg);
    ts.absorb(label::HR, &hr);
    let mut st = ts.chal(label::LCS_GAMMA);
    let gammas: Vec<K> = (0..cons.len()).map(|_| st.k::<K>()).collect();
    let q = prover.q(&gammas, &cons);
    let mut qb = Vec::new();
    q.iter().for_each(|c| ser_k(c, &mut qb));
    ts.absorb(label::LCS_Q, &qb);
    let e = ts.chal(label::OPEN).leaf_set(p.n_leaves(), p.s_prime);
    let op = prover.open(&e);
    Run { root: prover.decs().root().to_vec(), p, dg, hr, gammas, cons, q, e, op }
}

fn run<K: Ext>(p: Params, seed: u64) -> Run<K> {
    run_with(p, seed, |_, _| vec![])
}

fn honest<K: Ext>(p: Params) {
    assert!(run::<K>(p, 1).verify());
}

#[test]
fn honest_k4() {
    honest::<K4>(small(Lambda::L100));
}
#[test]
fn honest_k5() {
    honest::<K5>(small(Lambda::L128));
}
#[test]
fn honest_real_k5() {
    honest::<K5>(Params::best(Lambda::L128, 4096));
}
#[test]
fn honest_real_k4() {
    honest::<K4>(Params::best(Lambda::L100, 4096));
}

fn masks<K: Ext>(p: Params) {
    let mut rng = StdRng::seed_from_u64(9);
    let eta = K::ETA;
    let m = sample_mask_pieces(&p, eta, &mut rng);
    assert_eq!(m.len(), 2 * eta);
    for a in 0..eta {
        let (m1, m2) = (&m[2 * a], &m[2 * a + 1]);
        assert_eq!(m1.len(), p.s + p.s_prime);
        assert_eq!(m2.len(), p.s + p.s_prime);
        let mut full = vec![F::ZERO; p.d_q() + 1];
        for (i, &c) in m1.iter().enumerate() {
            full[i] += c;
        }
        for (i, &c) in m2.iter().enumerate() {
            full[p.s + i] += c;
        }
        let sum = (0..p.s).fold(F::ZERO, |acc, j| acc + eval(&full, coset_point(j)));
        assert_eq!(sum, F::ZERO);
    }
}

#[test]
fn mask_sums_to_zero() {
    masks::<K4>(small(Lambda::L100));
    masks::<K5>(small(Lambda::L128));
    masks::<K5>(Params::best(Lambda::L128, 4096));
}

fn false_constraint<K: Ext>(p: Params) {
    let mut r = run::<K>(p, 2);
    r.cons[1].rhs += K::ONE;
    assert!(!r.verify());
}

fn tamper_q<K: Ext>(p: Params) {
    let r = run::<K>(p, 3);
    for t in 0..r.q.len() {
        let mut r2 = Run { q: r.q.clone(), op: r.op.clone(), ..clone_run(&r) };
        r2.q[t] += K::ONE;
        assert!(!r2.verify(), "q coefficient {t}");
    }
}

fn clone_run<K: Ext>(r: &Run<K>) -> Run<K> {
    Run {
        p: r.p.clone(),
        root: r.root.clone(),
        dg: r.dg.clone(),
        hr: r.hr.clone(),
        gammas: r.gammas.clone(),
        cons: r.cons.iter().map(|c| Constraint { coeffs: c.coeffs.clone(), rhs: c.rhs }).collect(),
        q: r.q.clone(),
        e: r.e.clone(),
        op: r.op.clone(),
    }
}

fn tamper_rest<K: Ext>(p: Params) {
    let r = run::<K>(p, 4);
    assert!(r.verify());
    // every word of the first and last opened row, plus one of each other row
    for j in 0..r.e.len() {
        for i in 0..r.p.n_tot() {
            if j == 0 || j + 1 == r.e.len() || i == j {
                let mut r2 = clone_run(&r);
                r2.op.rows_at_e[j][i] += F::ONE;
                assert!(!r2.verify(), "word {j} {i}");
            }
        }
    }
    for k in 0..r.gammas.len() {
        let mut r2 = clone_run(&r);
        r2.gammas[k] += K::ONE;
        assert!(!r2.verify(), "gamma {k}");
    }
    // wrong shapes: none may panic
    let mut r2 = clone_run(&r);
    r2.gammas.pop();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.q.push(K::ZERO);
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.q.pop();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.q.clear();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.op.rows_at_e.pop();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.op.rows_at_e[0].pop();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.op.rows_at_e[1].push(F::ZERO);
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.op.rows_at_e.clear();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.op.decs.siblings.pop();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.op.decs.md_at_e.clear();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.op.decs.r_at_s.pop();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.op.decs.tapes[0].pop();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.cons[0].coeffs.push((r.p.vec_len, K::ONE));
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.cons[0].coeffs.push((usize::MAX, K::ONE));
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.e.pop();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.root.pop();
    assert!(!r2.verify());
    let mut r2 = clone_run(&r);
    r2.dg.pop();
    assert!(!r2.verify());
}

#[test]
fn false_constraint_rejected() {
    false_constraint::<K4>(small(Lambda::L100));
    false_constraint::<K5>(small(Lambda::L128));
    false_constraint::<K5>(Params::best(Lambda::L128, 4096));
}

#[test]
fn tamper_q_every_coefficient() {
    tamper_q::<K4>(small(Lambda::L100));
    tamper_q::<K5>(small(Lambda::L128));
}

#[test]
fn tamper_q_real() {
    let r = run::<K5>(Params::best(Lambda::L128, 4096), 3);
    for t in [0, 1, r.q.len() / 2, r.q.len() - 1] {
        let mut r2 = clone_run(&r);
        r2.q[t] += K5::ONE;
        assert!(!r2.verify(), "q coefficient {t}");
    }
}

#[test]
fn tamper_words_gammas_shapes() {
    tamper_rest::<K4>(small(Lambda::L100));
    tamper_rest::<K5>(small(Lambda::L128));
}

/// Spec 3.5: a K-linear constraint on a trace element t with coefficient psi
/// has coefficient psi * beta_a at position omega + j*eta + a.
fn k_valued<K: Ext>(p: Params) {
    let eta = K::ETA;
    let base = 10;
    let mut rng = StdRng::seed_from_u64(77);
    let (psi, t): (K, K) = (rand_k(&mut rng), rand_k(&mut rng));
    let r = run_with::<K>(p, 5, |u, _| {
        u[base..base + eta].copy_from_slice(t.coords());
        let coeffs = (0..eta)
            .map(|a| {
                let mut unit = vec![F::ZERO; eta];
                unit[a] = F::ONE;
                (base + a, psi * K::from_coords(&unit))
            })
            .collect();
        vec![Constraint { coeffs, rhs: K::ZERO }]
    });
    // the helper recomputed rhs from u; it must be psi * t
    assert_eq!(r.cons.last().unwrap().rhs, psi * t);
    assert!(r.verify());
}

#[test]
fn k_valued_constraint() {
    k_valued::<K4>(small(Lambda::L100));
    k_valued::<K5>(small(Lambda::L128));
}

/// Q + delta * X^t * prod_{j<s}(X - c_j) keeps the sum over Om; only the point check can reject it.
fn om_preserving<K: Ext>(p: Params) {
    let r = run::<K>(p, 6);
    let mut prod = vec![F::ONE];
    for j in 0..r.p.s {
        let c = coset_point(j);
        let mut next = vec![F::ZERO; prod.len() + 1];
        for (i, &x) in prod.iter().enumerate() {
            next[i + 1] += x;
            next[i] -= c * x;
        }
        prod = next;
    }
    for t in [0, 1, r.p.s_prime / 2, r.p.s_prime - 1 + r.p.s] {
        let t = t.min(r.p.d_q() - r.p.s);
        for delta in [K::ONE, K::TWO, -K::ONE] {
            let mut r2 = clone_run(&r);
            for (i, &c) in prod.iter().enumerate() {
                r2.q[t + i] += delta * c;
            }
            assert!(!r2.verify(), "t={t}");
        }
    }
}

#[test]
fn point_check_catches_om_preserving_change() {
    om_preserving::<K4>(small(Lambda::L100));
    om_preserving::<K5>(small(Lambda::L128));
}

/// A false rhs and a constant-term shift that makes the sum check pass.
fn false_rhs_shifted_q<K: Ext>(p: Params) {
    let r = run::<K>(p, 7);
    let s_inv = K::from(F::from_usize(r.p.s).inverse());
    for k in 0..r.cons.len() {
        let mut r2 = clone_run(&r);
        r2.cons[k].rhs += K::ONE;
        r2.q[0] += r.gammas[k] * s_inv;
        assert!(!r2.verify(), "constraint {k}");
    }
}

#[test]
fn point_check_catches_false_rhs_with_shifted_q() {
    false_rhs_shifted_q::<K4>(small(Lambda::L100));
    false_rhs_shifted_q::<K5>(small(Lambda::L128));
}

fn no_panic(r: &Run<impl Ext + std::panic::RefUnwindSafe>) {
    let ok = std::panic::catch_unwind(|| r.verify());
    assert!(matches!(ok, Ok(false)));
}

#[test]
fn hand_built_params_do_not_panic() {
    let base = run::<K4>(small(Lambda::L100), 8);
    assert!(base.verify());
    for f in [
        (|p: &mut Params| p.log_n = 30) as fn(&mut Params),
        |p| p.log_n = 64,
        |p| p.s = 0,
        |p| {
            p.s = 0;
            p.s_prime = 0
        },
        |p| p.s_prime = 0,
        |p| p.s_prime = usize::MAX,
        |p| p.s = usize::MAX,
        |p| p.n = 0,
        |p| p.n = usize::MAX,
        |p| p.eta_decs = 0,
        |p| p.vec_len = 0,
    ] {
        let mut r = clone_run(&base);
        f(&mut r.p);
        no_panic(&r);
    }
}

/// Spec 3.3, pinned against raw draws: from one seed, every coefficient of the sampled pieces equals
/// the raw draw, except the constant coefficient of the first piece, which is the raw draw minus
/// sigma / s, where sigma is the sum over Om of M_a(x) = M_{a,1}(x) + x^s M_{a,2}(x) for the raw pair.
#[test]
fn mask_sampling_rule() {
    for (p, seed) in [
        (small(Lambda::L100), 1u64),
        (Params::new(Lambda::L128, 4096, 61).unwrap(), 2),
        (Params::new(Lambda::L100, 4096, 70).unwrap(), 3),
    ] {
        let eta = p.lambda.eta();
        let len = p.s + p.s_prime;
        let pieces = sample_mask_pieces(&p, eta, &mut StdRng::seed_from_u64(seed));
        assert_eq!(pieces.len(), 2 * eta);
        let mut raw = StdRng::seed_from_u64(seed);
        for a in 0..eta {
            let m1: Vec<F> = (0..len).map(|_| rand_f(&mut raw)).collect();
            let m2: Vec<F> = (0..len).map(|_| rand_f(&mut raw)).collect();
            let sigma = (0..p.s).fold(F::ZERO, |acc, j| {
                let x = coset_point(j);
                acc + eval(&m1, x) + x.exp_u64(p.s as u64) * eval(&m2, x)
            });
            assert_ne!(sigma, F::ZERO, "a vanishing sigma would make the check below vacuous");
            assert_eq!(pieces[2 * a][1..], m1[1..], "a = {a}");
            assert_eq!(pieces[2 * a][0], m1[0] - sigma * F::from_usize(p.s).inverse(), "a = {a}");
            assert_eq!(pieces[2 * a + 1], m2, "a = {a}");
            let sum = (0..p.s).fold(F::ZERO, |acc, j| {
                let x = coset_point(j);
                acc + eval(&pieces[2 * a], x) + x.exp_u64(p.s as u64) * eval(&pieces[2 * a + 1], x)
            });
            assert_eq!(sum, F::ZERO, "a = {a}");
        }
    }
}
