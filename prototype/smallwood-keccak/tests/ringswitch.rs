mod common;
use common::{Rng, Run, honest_run, mle};
use smallwood_keccak::field::*;
use smallwood_keccak::layout::{pack, w_star};
use smallwood_keccak::merge::*;
use smallwood_keccak::params::Variant;
use smallwood_keccak::ringswitch::*;
use smallwood_keccak::sumcheck::{Form, TraceAlloc, prove_masked};
use smallwood_keccak::transcript::{Transcript, label};

const SHAPES: [(usize, usize); 2] = [(3, 3), (1, 12)];

/// A run extended through the merge: transcripts, allocators and the accepted rho_w.
struct Merged {
    run: Run,
    tr_p: Transcript,
    tr_v: Transcript,
    alloc_p: TraceAlloc,
    alloc_v: TraceAlloc,
    rho_w: Vec<K>,
    packed: Vec<I>,
}

fn merged(n: usize, phi: usize, seed: u64) -> Merged {
    let run = honest_run(Variant::ZFree, n, phi, seed);
    let (mut tr_p, mut alloc_p) = (run.tr_p.clone(), run.alloc_p.clone());
    let (msgs, rho_w) = merge_prove(&mut tr_p, &run.sh, &run.maps, &run.pts, &run.w_star, &run.t, &mut alloc_p, &MergeOpts::default()).unwrap();
    let (mut tr_v, mut alloc_v) = (run.tr_v.clone(), run.alloc_v.clone());
    merge_verify(&mut tr_v, &run.sh, &run.public, &run.maps, &run.lay, &msgs, &mut alloc_v, &MergeOpts::default()).unwrap();
    let packed = pack(&run.sh, &run.w_star);
    Merged { run, tr_p, tr_v, alloc_p, alloc_v, rho_w, packed }
}

fn mle_packed(w: &[I], r: &[K]) -> K {
    let e = eq_table(r);
    w.iter().zip(&e).fold(K::ZERO, |a, (&x, &y)| a + y.mul_i(x))
}

fn ks(rng: &mut Rng, n: usize) -> Vec<K> {
    (0..n).map(|_| rng.k()).collect()
}

#[test]
fn lam_c4() {
    let mut rng = Rng(31);
    for (n, phi) in SHAPES {
        let m = merged(n, phi, 31);
        let tail = &m.rho_w[4..];
        for _ in 0..100 {
            let (r2, rs) = (ks(&mut rng, 7), ks(&mut rng, tail.len()));
            let h = h_table(tail, &r2);
            let e = eq_table(&rs);
            assert_eq!(h.len(), 1 << tail.len());
            let want = h.iter().zip(&e).fold(K::ZERO, |a, (&x, &y)| a + x * y);
            assert_eq!(lam_rs(tail, &r2, &rs), want);
            let et = eq_table(tail);
            let brute = (0..1usize << tail.len()).fold(K::ZERO, |a, x| {
                let inner = (0..128usize).filter(|&u| et[x].bit(u)).fold(K::ZERO, |s, u| {
                    let bits: Vec<K> = (0..7).map(|j| if u >> j & 1 == 1 { K::ONE } else { K::ZERO }).collect();
                    s + eq_eval(&bits, &r2)
                });
                a + e[x] * inner
            });
            assert_eq!(lam_rs(tail, &r2, &rs), brute);
        }
    }
}

#[test]
fn identity_c4() {
    let mut rng = Rng(32);
    for (n, phi) in SHAPES {
        let m = merged(n, phi, 32);
        let tail = &m.rho_w[4..];
        let ss = sshat(&s_hat(&m.run.w_star, m.run.sh.l_star, tail));
        for _ in 0..100 {
            let r2 = ks(&mut rng, 7);
            let h = h_table(tail, &r2);
            let lhs = m.packed.iter().zip(&h).fold(K::ZERO, |a, (&w, &x)| a + x.mul_i(w));
            let e = eq_table(&r2);
            let rhs = ss.iter().zip(&e).fold(K::ZERO, |a, (&x, &y)| a + y.mul_i(x));
            assert_eq!(lhs, rhs);
        }
    }
}

#[test]
fn s_is_mle() {
    for (n, phi) in SHAPES {
        let m = merged(n, phi, 33);
        let sh = &m.run.sh;
        let s = s_hat(&m.run.w_star, sh.l_star, &m.rho_w[4..]);
        let eh = eq_table(&m.rho_w[..4]);
        let got = s.iter().zip(&eh).fold(K::ZERO, |a, (&x, &y)| a + x * y);
        assert_eq!(got, mle(&m.run.w_star, &m.rho_w));
    }
}

/// Runs prover and verifier on `chat3`; `tamper` edits the messages in between.
fn run_rs(m: &Merged, a: K, chat3: &Form, tamper: &dyn Fn(&mut RsMsgs)) -> (RsMsgs, RsCons, Transcript, Transcript, (TraceAlloc, TraceAlloc)) {
    let (mut tp, mut ap) = (m.tr_p.clone(), m.alloc_p.clone());
    let tail = &m.rho_w[4..];
    let mut msgs = rs_prove(&mut tp, &m.run.sh, &m.run.w_star, &m.packed, tail, &m.run.t, &mut ap);
    tamper(&mut msgs);
    let (mut tv, mut av) = (m.tr_v.clone(), m.alloc_v.clone());
    let cons = rs_verify(&mut tv, &m.run.sh, &msgs, a, chat3, &m.rho_w, &mut av).unwrap();
    (msgs, cons, tp, tv, (ap, av))
}

#[test]
fn completeness() {
    let mut rng = Rng(34);
    for (n, phi) in SHAPES {
        let m = merged(n, phi, 34);
        let ls = m.run.sh.l_star as usize;
        let a = rng.k();
        let chat3 = Form::constant(a * mle(&m.run.w_star, &m.rho_w));
        let (msgs, cons, tp, tv, (ap, av)) = run_rs(&m, a, &chat3, &|_| {});
        assert_eq!(cons.rs.eval(&m.run.t), K::ZERO);
        assert_eq!(cons.rho_rs.len(), ls);
        assert_eq!(msgs.rounds.len(), ls);
        assert_eq!(cons.lam * mle_packed(&m.packed, &cons.rho_rs) + cons.chat4.eval(&m.run.t), K::ZERO);
        assert_eq!(tp.state(), tv.state());
        assert_eq!((ap.used(), av.used()), (m.alloc_p.used() + 2 * ls, m.alloc_v.used() + 2 * ls));
    }
}

#[test]
fn wrong_s_hat() {
    let mut rng = Rng(35);
    let m = merged(3, 3, 35);
    let a = rng.k();
    let chat3 = Form::constant(a * mle(&m.run.w_star, &m.rho_w));
    for v in 0..16 {
        let (_, cons, ..) = run_rs(&m, a, &chat3, &|ms| ms.s_hat[v] = ms.s_hat[v] + K::ONE);
        let e_fin = cons.lam * mle_packed(&m.packed, &cons.rho_rs) + cons.chat4.eval(&m.run.t);
        assert!(cons.rs.eval(&m.run.t) != K::ZERO || e_fin != K::ZERO, "v={v}");
    }
}

/// 6.3 (g): s_hat changed in two entries so that sum_v eq(rho_head, v) s_hat_v, hence RS, is unchanged; the prover
/// absorbs the tampered s_hat itself and runs the sum-check honestly. The tampered sshat gives the sum-check a false
/// initial claim, so E_fin is false at the honest t.
#[test]
fn s_hat_swap_keeps_rs_breaks_e_fin() {
    let mut rng = Rng(38);
    let m = merged(3, 3, 38);
    let (sh, t) = (&m.run.sh, &m.run.t);
    let a = rng.k();
    let chat3 = Form::constant(a * mle(&m.run.w_star, &m.rho_w));
    let tail = &m.rho_w[4..];
    let mut s = s_hat(&m.run.w_star, sh.l_star, tail);
    let eh = eq_table(&m.rho_w[..4]);
    s[0] = s[0] + eh[1];
    s[1] = s[1] + eh[0];
    let ser = |xs: &[K]| xs.iter().flat_map(|&x| x.0.to_le_bytes()).collect::<Vec<u8>>();
    let (mut tp, mut ap) = (m.tr_p.clone(), m.alloc_p.clone());
    tp.absorb(label::RS_S, &ser(&s));
    let r2 = tp.chal(label::RS_R2).ks(7);
    let mut packed: Vec<K> = m.packed.iter().map(|&x| K::from_i(x)).collect();
    packed.resize(1 << sh.l_star, K::ZERO);
    let out = prove_masked(vec![h_table(tail, &r2), packed], 2, &|v| v[0] * v[1], t, &mut ap, &mut |_, ms| {
        tp.absorb(label::RSC, &ser(ms));
        Ok(tp.chal(label::RSC_R).k())
    })
    .unwrap();
    let msgs = RsMsgs { s_hat: s, rounds: out.msgs.iter().map(|x| [x[0], x[1]]).collect() };
    let (mut tv, mut av) = (m.tr_v.clone(), m.alloc_v.clone());
    let cons = rs_verify(&mut tv, sh, &msgs, a, &chat3, &m.rho_w, &mut av).unwrap();
    assert_eq!(tp.state(), tv.state());
    assert_eq!(cons.rs.eval(t), K::ZERO, "RS holds");
    assert!(cons.lam * mle_packed(&m.packed, &cons.rho_rs) + cons.chat4.eval(t) != K::ZERO, "E_fin is false");
}

#[test]
fn rs_verify_zero_factor() {
    let m = merged(3, 3, 36);
    let mut rng = Rng(36);
    let chat3 = Form::constant(rng.k());
    let (_, cons, ..) = run_rs(&m, K::ZERO, &chat3, &|_| {});
    assert_eq!(cons.rs, chat3);
}

#[test]
fn masks_hide_s_hat() {
    let m = merged(3, 3, 37);
    let (sh, tail) = (&m.run.sh, &m.rho_w[4..]);
    let w = m.run.w_star[2048..2048 + sh.omega_f].to_vec();
    let mut rng = Rng(37);
    let mut sets = Vec::new();
    let mut seen = [false; 128 * 2];
    for i in 0..200 {
        let masks: [u128; 16] = std::array::from_fn(|_| rng.u128());
        let s = s_hat(&w_star(sh, &w, &masks), sh.l_star, tail);
        for u in 0..128 {
            seen[2 * u + s[0].bit(u) as usize] = true;
        }
        if i < 2 {
            sets.push(s);
        }
    }
    assert!((0..16).all(|v| sets[0][v] != sets[1][v]));
    assert!(seen.iter().all(|&b| b));
}
