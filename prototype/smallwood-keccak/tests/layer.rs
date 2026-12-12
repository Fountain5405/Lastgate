mod common;
use common::{Rng, mle};
use rand::SeedableRng;
use rand::rngs::StdRng;
use smallwood_keccak::field::*;
use smallwood_keccak::keccak::matrices;
use smallwood_keccak::keccak::a_tilde_eval;
use smallwood_keccak::layer::*;
use smallwood_keccak::layout::*;
use smallwood_keccak::params::{ParamSet, Shape, Variant};
use smallwood_keccak::sumcheck::{Form, TraceAlloc};
use smallwood_keccak::transcript::Transcript;

const SHAPES: [(usize, usize); 2] = [(3, 3), (1, 12)];
const VARIANTS: [Variant; 2] = [Variant::ZFree, Variant::ZCommitted];

struct Case {
    ps: ParamSet,
    sh: Shape,
    public: Public,
    layers: Vec<Vec<bool>>,
    t: Vec<K>,
    a_in: Vec<bool>,
    a_out: Vec<bool>,
}

fn case(variant: Variant, n: usize, phi: usize, seed: u64) -> Case {
    let ps = ParamSet::best(variant, n, phi, 2048).unwrap();
    let sh = ps.shape;
    let (public, w) = random_statement(n, &mut StdRng::seed_from_u64(seed));
    let tr = trace(&public, &w);
    let layers: Vec<Vec<bool>> = (0..=sh.d).map(|j| layer_values(&sh, &tr, j)).collect();
    let mut rng = Rng(seed);
    let t = (0..sh.tau_prime).map(|_| rng.k()).collect();
    let ws = w_star(&sh, &witness_bits(&sh, &tr), &[0; 16]);
    let am = affine_maps(&sh);
    let slots = |m: &[(usize, usize)]| {
        let mut u = vec![false; 1 << sh.l_slots()];
        m.iter().for_each(|&(s, p)| u[s] = ws[p]);
        u
    };
    Case { ps, sh, public, a_in: slots(&am.a_in), a_out: slots(&am.a_out), layers, t }
}

fn cases() -> Vec<Case> {
    VARIANTS.iter().flat_map(|&v| SHAPES.map(|(n, phi)| case(v, n, phi, 7 + n as u64))).collect()
}

fn prove(c: &Case, layers: &[Vec<bool>]) -> (Transcript, usize, K, Vec<LayerMsgs>, Points) {
    let mut tr = Transcript::init(&c.ps, &c.public);
    let mut alloc = TraceAlloc::default();
    let (m_out, msgs, pts) = layers_prove(&mut tr, &c.sh, layers, &c.t, &mut alloc);
    (tr, alloc.used(), m_out, msgs, pts)
}

fn verify(c: &Case, m_out: K, msgs: &[LayerMsgs]) -> (Transcript, usize, Result<LayersOut, smallwood_keccak::error::Reject>) {
    let mut tr = Transcript::init(&c.ps, &c.public);
    let mut alloc = TraceAlloc::default();
    let out = layers_verify(&mut tr, &c.sh, m_out, msgs, &mut alloc);
    (tr, alloc.used(), out)
}

/// Every MulCons holds at t, (Out) and (In).
fn holds(c: &Case, out: &LayersOut) -> bool {
    let t = &c.t;
    let p = &out.points;
    out.mults.iter().all(|m| m.psi1.eval(t) * m.psi2.eval(t) == m.psi3.eval(t))
        && mle(&c.a_out, &p.rho_d) + b_out_tilde(&c.sh, &c.public, &p.rho_d) == out.psi_d.eval(t)
        && p.lam_0 * (mle(&c.a_in, &p.rho_0) + b_in_tilde(&c.sh, &c.public, &p.rho_0)) == out.psi_0.eval(t)
}

fn slots_mut(ms: &mut [LayerMsgs]) -> Vec<&mut K> {
    ms.iter_mut()
        .flat_map(|m| {
            m.l1.iter_mut().flat_map(|a| a.iter_mut()).chain(m.vals.iter_mut()).chain(m.l2.iter_mut().flat_map(|a| a.iter_mut()))
        })
        .collect()
}

#[test]
fn w_top_c4() {
    let mut rng = Rng(1);
    for v in VARIANTS {
        for (n, phi) in SHAPES {
            let sh = Shape::new(v, n, phi);
            let l = sh.l_slots() as usize;
            for _ in 0..100 {
                let (rho, r): (Vec<K>, Vec<K>) = ((0..l).map(|_| rng.k()).collect(), (0..l).map(|_| rng.k()).collect());
                let want = if v == Variant::ZCommitted {
                    eq_eval(&rho, &r)
                } else {
                    let (er, ed) = (eq_table(&r), eq_table(&rho));
                    (0..1 << l).filter(|&b| sel(&sh, b)).fold(K::ZERO, |a, b| a + er[b] * ed[b])
                };
                assert_eq!(w_top_tilde(&sh, &rho, &r), want);
            }
        }
    }
}

#[test]
fn a_combo_brute() {
    let mut rng = Rng(2);
    let m = matrices();
    let alpha = [rng.k(), rng.k(), rng.k()];
    let (rx, ry): (Vec<K>, Vec<K>) = ((0..11).map(|_| rng.k()).collect(), (0..11).map(|_| rng.k()).collect());
    let want = alpha[0] * a_tilde_eval(&m.off, &rx, &ry)
        + alpha[1] * a_tilde_eval(&m.left, &rx, &ry)
        + alpha[2] * a_tilde_eval(&m.right, &rx, &ry);
    assert_eq!(a_combo(&alpha, &rx, &ry), want);
}

#[test]
fn completeness() {
    for c in cases() {
        let (tp, used_p, m_out, msgs, pts) = prove(&c, &c.layers);
        let (tv, used_v, out) = verify(&c, m_out, &msgs);
        let out = out.unwrap();
        assert_eq!(tp.state(), tv.state());
        let want = 1 + c.sh.d * (3 * c.sh.l_slots() as usize + 3 + 22);
        assert_eq!((used_p, used_v), (want, want));
        assert_eq!(out.mults.len(), c.sh.d);
        assert_eq!(out.points.rho_d, pts.rho_d);
        assert_eq!(out.points.rho_0, pts.rho_0);
        assert_eq!(out.points.lam_0, pts.lam_0);
        assert!(holds(&c, &out), "{:?} n={}", c.sh.variant, c.sh.n);
    }
}

#[test]
fn corrupt_layer() {
    for c in cases() {
        for j in 1..c.sh.d {
            let mut layers = c.layers.clone();
            let slot = idx(&c.sh, 5, 0, 0);
            layers[j][slot] ^= true;
            let (_, _, m_out, msgs, _) = prove(&c, &layers);
            let out = verify(&c, m_out, &msgs).2.unwrap();
            assert!(!holds(&c, &out), "{:?} n={} j={j}", c.sh.variant, c.sh.n);
        }
    }
}

#[test]
fn tamper_message() {
    for c in cases() {
        let (_, _, m_out, msgs, _) = prove(&c, &c.layers);
        let out = verify(&c, m_out + K::ONE, &msgs).2.unwrap();
        assert!(!holds(&c, &out), "m_out");
        let count = slots_mut(&mut msgs.clone()).len();
        for i in 0..count {
            let mut bad = msgs.clone();
            let x = &mut *slots_mut(&mut bad)[i];
            *x = *x + K::ONE;
            let out = verify(&c, m_out, &bad).2.unwrap();
            assert!(!holds(&c, &out), "{:?} n={} position {i}", c.sh.variant, c.sh.n);
        }
    }
}

#[test]
fn layer_verify_zero_lambda() {
    let mut rng = Rng(3);
    for c in cases() {
        let ls = c.sh.l_slots() as usize;
        for j in [0, c.sh.d - 1] {
            let claim = Claim { lam: K::ZERO, rho: (0..ls).map(|_| rng.k()).collect(), psi: Form::constant(rng.k()) };
            let msgs = LayerMsgs {
                l1: (0..ls).map(|_| [rng.k(), rng.k(), rng.k()]).collect(),
                vals: [rng.k(), rng.k(), rng.k()],
                l2: (0..11).map(|_| [rng.k(), rng.k()]).collect(),
            };
            let mut tr = Transcript::init(&c.ps, &c.public);
            let (next, m) = layer_verify(&mut tr, &c.sh, j, &claim, &msgs, &mut TraceAlloc::default()).unwrap();
            assert_eq!(m.psi1, Form::default());
            assert_eq!(next.rho.len(), ls);
        }
    }
}
