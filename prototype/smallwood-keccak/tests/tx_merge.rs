mod common;
mod d3b;
use common::Rng;
use d3b::tx_cases::{forced, honest};
use d3b::{eq_at, mle256, rank256, rk256, tr0};
use smallwood_keccak::field::K256;
use smallwood_keccak::layer::{LayersOut, MulCons, Points, layers_prove, layers_verify};
use smallwood_keccak::layout::{layer_values, w_star_ext};
use smallwood_keccak::linearize::{lin_prove, lin_prove_unchecked_TEST_ONLY, lin_verify};
use smallwood_keccak::merge::*;
use smallwood_keccak::params::{HEAD, Proto, Shape};
use smallwood_keccak::product::*;
use smallwood_keccak::sumcheck::{Form, TraceAlloc};
use smallwood_keccak::transcript::{Transcript, label};
use smallwood_keccak::tx_layout::*;
use std::sync::OnceLock;

fn sh() -> Shape {
    Shape::of(Proto::Tx, 76, 4)
}

/// The whole table eq(rho, y), y < 2^len, by doubling; written here.
fn eq_full(rho: &[K256]) -> Vec<K256> {
    let mut t = vec![K256::ONE];
    for &r in rho {
        let n = t.len();
        let hi: Vec<K256> = t.iter().map(|&x| x * r).collect();
        t.extend(hi);
        (0..n).for_each(|i| t[i] = t[i] * (K256::ONE + r));
    }
    t
}

struct Fx {
    ws: Vec<bool>,
    t: Vec<K256>,
    b: [Vec<usize>; 3],
    parts: smallwood_keccak::layout::PublicParts,
    lay: LayersOut<K256>,
    pc: PcOut<K256>,
    tr_p: Transcript,
    tr_v: Transcript,
    ap: TraceAlloc,
    av: TraceAlloc,
}

/// Layers and product check of the honest KAT transaction, prover and verifier, with random masks and trace.
fn fx() -> &'static Fx {
    static F: OnceLock<Fx> = OnceLock::new();
    F.get_or_init(|| {
        let (sh, c, mut rng) = (sh(), honest(), Rng(11));
        let region = region_bits(&forced("honest"));
        let tr = tx_trace(&input_blocks(&region));
        let masks: [K256; 16] = std::array::from_fn(|_| rk256(&mut rng));
        let ws = w_star_ext::<K256>(&sh, &tx_witness_bits(&sh, &region, &tr), &masks);
        let layers: Vec<Vec<bool>> = (0..=sh.d).map(|j| layer_values(&sh, &tr, j)).collect();
        let t: Vec<K256> = (0..sh.tau_prime).map(|_| rk256(&mut rng)).collect();
        let b = b_rows(c.public.fee);
        let (mut tr_p, mut ap) = (tr0(), TraceAlloc::default());
        let (m_out, msgs, _) = layers_prove(&mut tr_p, &sh, &layers, &t, &mut ap);
        let (mut tr_v, mut av) = (tr0(), TraceAlloc::default());
        let lay = layers_verify(&mut tr_v, &sh, m_out, &msgs, &mut av).unwrap();
        assert_eq!((ap.used(), av.used()), (511, 511));
        let (pm, _) = pc_prove(&mut tr_p, &columns(table(), &b, &ws), &t, &mut ap);
        let pc = pc_verify(&mut tr_v, &pm, &mut av).unwrap();
        assert_eq!((ap.used(), av.used()), (559, 559));
        Fx { ws, t, b, parts: tx_parts(&c.public), lay, pc, tr_p, tr_v, ap, av }
    })
}

#[test]
fn gammas_unit() {
    // five single-pair claims at distinct y over l_w = 7 (l_star = 3), point empty, low_bits 0
    let (l_w, l_star, ys) = (7u32, 3u32, [3usize, 20, 41, 77, 120]);
    // the five consecutive 32-byte blocks of CHAL(MERGE_GAMMA), read as 16-byte halves (low half first)
    let raw = tr0().chal(label::MERGE_GAMMA).ks(10);
    let want: Vec<K256> = (0..5).map(|i| K256([raw[2 * i].0, raw[2 * i + 1].0])).collect();
    for i in 0..5 {
        assert!((i + 1..5).all(|j| want[i] != want[j]));
    }
    let mut rng = Rng(3);
    let ws: Vec<bool> = (0..1 << l_w).map(|_| rng.u64() & 1 == 1).collect();
    let t: Vec<K256> = (0..2 * l_w).map(|_| rk256(&mut rng)).collect();
    let pairs: Vec<[(usize, usize); 1]> = ys.iter().map(|&y| [(0, y)]).collect();
    for nz in 0..5 {
        let claims: Vec<MergeClaim<K256>> = (0..5)
            .map(|c| MergeClaim {
                weight: if c == nz { K256::ONE } else { K256::ZERO },
                point: &[],
                low_bits: 0,
                pairs: &pairs[c],
                value: Form::constant(if c == nz && ws[ys[c]] { K256::ONE } else { K256::ZERO }),
            })
            .collect();
        let (msgs, _) = merge_prove_claims(&mut tr0(), l_w, &claims, &ws, &t, &mut TraceAlloc::default(), &MergeOpts::default()).unwrap();
        let out = merge_verify_claims(&mut tr0(), l_w, l_star, &claims, &msgs, &mut TraceAlloc::default(), &MergeOpts::default()).unwrap();
        assert_eq!(out.gammas, want);
        let a = a_table_claims(l_w, &out.gammas, &claims);
        for (y, &v) in a.iter().enumerate() {
            assert_eq!(v, if y == ys[nz] { want[nz] } else { K256::ZERO }, "nonzero claim {nz}, y {y}");
        }
    }
}

#[test]
fn a_tilde_five_c4() {
    let (sh, mut rng) = (sh(), Rng(5));
    let (maps, parts, b) = (tx_affine_maps(&sh), &fx().parts, &fx().b);
    let (ls, lw) = (sh.l_slots() as usize, sh.l_w as usize);
    let rv = |rng: &mut Rng, n: usize| -> Vec<K256> { (0..n).map(|_| rk256(rng)).collect() };
    let lay = LayersOut::<K256> {
        points: Points { rho_d: rv(&mut rng, ls), rho_0: rv(&mut rng, ls), lam_0: rk256(&mut rng) },
        psi_d: Form::default(),
        psi_0: Form::default(),
        mults: vec![],
    };
    let m = || MulCons { psi1: Form::default(), psi2: Form::default(), psi3: Form::default() };
    let pc = PcOut::<K256> { tau_p: vec![], r: rv(&mut rng, 15), mu_p: K256::ZERO, hats: Default::default(), mul: m() };
    let claims = tx_claims(&sh, &maps, table(), parts, b, &lay, &pc);
    let gammas = rv(&mut rng, 5);
    let a = a_table_claims(sh.l_w, &gammas, &claims);
    assert_eq!(a.len(), 1 << lw);
    assert!(a[..4096].iter().all(|&x| x == K256::ZERO));
    assert!(a[4096 + sh.omega_f..].iter().all(|&x| x == K256::ZERO));
    assert!(a[4096..4096 + sh.omega_f].iter().any(|&x| x != K256::ZERO));
    // a independent of the library: gamma_c weight_c sum eq(point_c, p) over the pair list of claim c
    let w = [K256::ONE, lay.points.lam_0, K256::ONE, K256::ONE, K256::ONE];
    let pts: [&[K256]; 5] = [&lay.points.rho_d, &lay.points.rho_0, &pc.r, &pc.r, &pc.r];
    let lists: [&[(usize, usize)]; 5] = [&maps.a_out, &maps.a_in, &table().a[0], &table().a[1], &table().a[2]];
    for y in [4096usize, 4097, 5000, 9999, 60_000, 4096 + sh.omega_f - 1] {
        let want = (0..5).fold(K256::ZERO, |s, c| {
            s + lists[c].iter().filter(|&&(_, yy)| yy == y).fold(K256::ZERO, |s, &(p, _)| s + gammas[c] * w[c] * eq_at(pts[c], p))
        });
        assert_eq!(a[y], want, "y {y}");
    }
    for _ in 0..100 {
        let rho_w = rv(&mut rng, lw);
        let e = eq_full(&rho_w);
        let want = a.iter().zip(&e).fold(K256::ZERO, |s, (&x, &y)| s + x * y);
        assert_eq!(a_tilde_claims(&gammas, &claims, &rho_w), want);
    }
}

#[test]
fn claim_values_independent() {
    let (sh, f) = (sh(), fx());
    let maps = tx_affine_maps(&sh);
    let claims = tx_claims(&sh, &maps, table(), &f.parts, &f.b, &f.lay, &f.pc);
    let p = &f.lay.points;
    // weight, point, low_bits and pair list against their sources
    assert_eq!(claims.iter().map(|c| c.weight).collect::<Vec<_>>(), [K256::ONE, p.lam_0, K256::ONE, K256::ONE, K256::ONE]);
    assert_eq!(claims.iter().map(|c| c.low_bits).collect::<Vec<_>>(), [11, 11, 15, 15, 15]);
    assert_eq!([claims[0].point, claims[1].point], [&p.rho_d[..], &p.rho_0[..]]);
    assert!(claims[2..].iter().all(|c| c.point == &f.pc.r[..]));
    assert_eq!(claims[0].pairs, &maps.a_out[..]);
    assert_eq!(claims[1].pairs, &maps.a_in[..]);
    for i in 0..3 {
        assert_eq!(claims[2 + i].pairs, &table().a[i][..]);
    }
    // value_c(t) == weight_c sum_{(p, y)} eq(point_c, p) w*(y), with w* the honest witness
    let expect = |c: &MergeClaim<K256>, point: &[K256]| c.pairs.iter().filter(|&&(_, y)| f.ws[y]).fold(K256::ZERO, |s, &(q, _)| s + eq_at(point, q)) * c.weight;
    for (i, c) in claims.iter().enumerate() {
        assert_eq!(c.value.eval(&f.t), expect(c, c.point), "claim {i}");
        // the check is sensitive: a wrong weight, point or value no longer matches
        let mut w = c.clone();
        w.weight = w.weight + K256::ONE;
        assert_ne!(w.value.eval(&f.t), expect(&w, w.point), "weight {i}");
        let mut pt = c.point.to_vec();
        pt[0] = pt[0] + K256::ONE;
        assert_ne!(c.value.eval(&f.t), expect(c, &pt), "point {i}");
        let v = c.value.add(&Form::constant(K256::ONE));
        assert_ne!(v.eval(&f.t), expect(c, c.point), "value {i}");
    }
    // trace indices of 3.11: t_out at 0, the product-check claims at 556..=558
    assert_eq!(f.lay.psi_d.terms, [(0, K256::ONE)]);
    for p in 0..3 {
        assert_eq!(f.pc.hats[p].terms, [(556 + p as u32, K256::ONE)]);
    }
}

#[test]
fn merge_complete_tx() {
    let (sh, f) = (sh(), fx());
    let maps = tx_affine_maps(&sh);
    let claims = tx_claims(&sh, &maps, table(), &f.parts, &f.b, &f.lay, &f.pc);
    let (mut tp, mut ap) = (f.tr_p.clone(), f.ap.clone());
    let (msgs, rho_w) = merge_prove_claims(&mut tp, sh.l_w, &claims, &f.ws, &f.t, &mut ap, &MergeOpts::default()).unwrap();
    let (mut tv, mut av) = (f.tr_v.clone(), f.av.clone());
    let out = merge_verify_claims(&mut tv, sh.l_w, sh.l_star, &claims, &msgs, &mut av, &MergeOpts::default()).unwrap();
    assert_eq!(tp.state(), tv.state());
    assert_eq!(f.tr_p.state(), f.tr_v.state());
    // merge entries 559..=596
    assert_eq!((ap.used(), av.used()), (597, 597));
    assert_eq!(out.rho_w, rho_w);
    assert_eq!(out.rho_w.len(), 19);
    assert_eq!(msgs.rounds.len(), 19);
    assert_eq!(msgs.ctrs.len(), 15);
    assert_eq!(out.gammas.len(), 5);
    assert_eq!(out.chat3.eval(&f.t), out.a_tilde * mle256(&f.ws, &out.rho_w));
    assert_eq!(rank256(&out.rho_w[HEAD..]), 256);
}

fn rand_form(rng: &mut Rng, base: u32) -> Form<K256> {
    let terms = (0..base).filter_map(|k| (rng.u64() % 3 == 0).then(|| (k, rk256(rng)))).collect();
    Form { c: rk256(rng), terms }
}

#[test]
fn lin_m7() {
    const BASE: usize = 30;
    let (mut rng, m) = (Rng(9), 7);
    let t: Vec<K256> = (0..BASE + m + 1).map(|_| rk256(&mut rng)).collect();
    let mults = |off: K256, rng: &mut Rng| -> Vec<MulCons<K256>> {
        (0..m)
            .map(|_| {
                let (psi1, psi2) = (rand_form(rng, BASE as u32), rand_form(rng, BASE as u32));
                let psi3 = Form::constant(psi1.eval(&t) * psi2.eval(&t) + off);
                MulCons { psi1, psi2, psi3 }
            })
            .collect()
    };
    let fresh = || {
        let mut a = TraceAlloc::default();
        (0..BASE).for_each(|_| {
            a.take();
        });
        (tr0(), a)
    };
    let good = mults(K256::ZERO, &mut rng);
    let ((mut tp, mut ap), (mut tv, mut av)) = (fresh(), fresh());
    let msgs = lin_prove(&mut tp, &good, &t, &mut ap);
    let forms = lin_verify(&mut tv, &good, &msgs, &mut av).unwrap();
    assert_eq!(tp.state(), tv.state());
    assert_eq!((ap.used(), av.used()), (BASE + 8, BASE + 8));
    assert!(forms.iter().all(|f| f.eval(&t) == K256::ZERO));
    let mut bad = mults(K256::ZERO, &mut rng);
    bad[4].psi3 = bad[4].psi3.add(&Form::constant(K256::ONE));
    let ((mut tp, mut ap), (mut tv, mut av)) = (fresh(), fresh());
    let msgs = lin_prove_unchecked_TEST_ONLY(&mut tp, &bad, &t, &mut ap);
    let forms = lin_verify(&mut tv, &bad, &msgs, &mut av).unwrap();
    assert_ne!(forms[1].eval(&t), K256::ZERO);
}
