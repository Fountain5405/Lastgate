mod common;
use common::{P, Rng, c2, honest_run, no_panic, ok, seeded};
use smallwood_keccak::error::{ProveError, Reject};
use smallwood_keccak::field::{I, K};
use smallwood_keccak::layout::{Public, pack, random_statement};
use smallwood_keccak::lcs::{Constraint, trace_pos};
use smallwood_keccak::linearize::{build_u, lin_prove, lin_verify};
use smallwood_keccak::merge::{MergeOpts, merge_prove, merge_verify};
use smallwood_keccak::params::{ParamError, ParamSet, TABLE1, Variant};
use smallwood_keccak::proof::{Proof, parse_fixed};
use smallwood_keccak::prover::{ProverHooks, prove_with_hooks_TEST_ONLY};
use smallwood_keccak::ringswitch::{rs_prove, rs_verify};
use smallwood_keccak::verifier::verify_with_forced_parameters_TEST_ONLY;
use smallwood_keccak::{prove, verify};

const VARIANTS: [Variant; 2] = [Variant::ZFree, Variant::ZCommitted];

/// The tau' masked trace values of 5.1 items 3, 4, 5, 8, 9, 10, in transcript order.
fn masked_values(p: &Proof) -> Vec<K> {
    let mut v = vec![p.m_out];
    for l in &p.layers {
        v.extend(l.l1.iter().flatten().chain(&l.vals).chain(l.l2.iter().flatten()));
    }
    v.extend(p.merge.rounds.iter().flatten());
    v.extend(p.rs.rounds.iter().flatten());
    v.extend(&p.lin.q);
    v.push(p.lin.v);
    v
}

#[test]
fn kat_statement_c2() {
    for v in VARIANTS {
        let ps = P(v, 1, 12, 2048);
        let (public, w) = c2();
        let proof = prove(&ps, &public, &w, &mut seeded(1)).unwrap();
        ok(&ps, &public, &proof);
        for bit in [0usize, 64, 200, 255] {
            let mut bad = public.clone();
            bad.y1[0][bit / 64] ^= 1 << (bit % 64);
            assert_eq!(prove(&ps, &bad, &w, &mut seeded(1)), Err(ProveError::InvalidWitness), "{v:?} bit {bit}");
            assert!(no_panic(|| verify(&ps, &bad, &proof)).is_err(), "{v:?} bit {bit}");
        }
    }
}

#[test]
fn round_trip_n2() {
    for v in VARIANTS {
        let ps = P(v, 2, 12, 2048);
        let (public, w) = random_statement(2, &mut seeded(7));
        ok(&ps, &public, &prove(&ps, &public, &w, &mut seeded(2)).unwrap());
    }
}

fn shapes_round_trip(shapes: &[(usize, usize)]) {
    for v in VARIANTS {
        for &(n, phi) in shapes {
            let ps = P(v, n, phi, 512);
            let (public, w) = random_statement(n, &mut seeded(n as u64 * 100 + phi as u64));
            ok(&ps, &public, &prove(&ps, &public, &w, &mut seeded(3)).unwrap());
        }
    }
}

#[test]
fn edge_shapes_round_trip() {
    shapes_round_trip(&[(1, 1), (1, 24), (2, 1)]);
}

#[test]
fn padding_round_trip() {
    shapes_round_trip(&[(3, 3), (3, 6)]);
}

#[test]
fn restart_round_trip() {
    let ps = P(Variant::ZFree, 1, 12, 2048);
    let (public, w) = c2();
    let hooks = ProverHooks { force_restarts: 2, ..Default::default() };
    let (restarted, n) = prove_with_hooks_TEST_ONLY(&ps, &public, &w, &mut seeded(5), &hooks).unwrap();
    assert_eq!(n, 2);
    ok(&ps, &public, &restarted);
    let (plain, n0) = prove_with_hooks_TEST_ONLY(&ps, &public, &w, &mut seeded(5), &ProverHooks::default()).unwrap();
    assert_eq!(n0, 0);
    assert_ne!(restarted[..32], plain[..32]);
    let ((a, _), (b, _)) = (parse_fixed(&ps, &restarted).unwrap(), parse_fixed(&ps, &plain).unwrap());
    let (ma, mb) = (masked_values(&a), masked_values(&b));
    assert_eq!(ma.len(), ps.shape.tau_prime);
    assert!(ma.iter().zip(&mb).all(|(x, y)| x != y));
    assert!(a.rs.s_hat.iter().zip(&b.rs.s_hat).all(|(x, y)| x != y));
}

#[test]
fn public_shape_and_param_gate() {
    let ps = P(Variant::ZFree, 2, 12, 2048);
    let (public, w) = random_statement(2, &mut seeded(9));
    let junk = vec![0u8; 100];
    let bad = [
        Public { y0: public.y0[..1].to_vec(), y1: public.y1[..1].to_vec() },
        Public { y0: [public.y0.clone(), public.y0[..1].to_vec()].concat(), y1: [public.y1.clone(), public.y1[..1].to_vec()].concat() },
        Public { y0: public.y0.clone(), y1: public.y1[..1].to_vec() },
    ];
    for b in &bad {
        assert_eq!(no_panic(|| verify(&ps, b, &junk)), Err(Reject::Public));
        assert_eq!(no_panic(|| prove(&ps, b, &w, &mut seeded(1))), Err(ProveError::Public));
    }
    // A forced (toy) set is not canonical; only the test entries accept it.
    let fp = ParamSet::forced_TEST_ONLY(Variant::ZFree, 1, 12, 1024, 32, 2, 22).unwrap();
    let (kp, kw) = c2();
    assert_eq!(no_panic(|| verify(&fp, &kp, &junk)), Err(Reject::Params(ParamError::NotCanonical)));
    assert_eq!(prove(&fp, &kp, &kw, &mut seeded(1)), Err(ProveError::Params(ParamError::NotCanonical)));
    let (fproof, _) = prove_with_hooks_TEST_ONLY(&fp, &kp, &kw, &mut seeded(1), &ProverHooks::default()).unwrap();
    assert_eq!(no_panic(|| verify_with_forced_parameters_TEST_ONLY(&fp, &kp, &fproof)), Ok(()));
    let canon = ParamSet::new(Variant::ZFree, 1, 12, 1024, 32).unwrap();
    assert!(no_panic(|| verify(&canon, &kp, &fproof)).is_err());
    // A proof under the canonical set is rejected under other parameters.
    let p1 = P(Variant::ZFree, 1, 12, 2048);
    let proof = prove(&p1, &kp, &kw, &mut seeded(1)).unwrap();
    for other in [
        ParamSet::new(Variant::ZFree, 1, 12, 2048, 22).unwrap(),
        ParamSet::new(Variant::ZFree, 1, 12, 1024, p1.s).unwrap(),
        P(Variant::ZCommitted, 1, 12, 2048),
    ] {
        assert!(no_panic(|| verify(&other, &kp, &proof)).is_err());
    }
}

#[test]
fn public_bytes_bound() {
    let ps = P(Variant::ZFree, 1, 12, 2048);
    let (public, w) = c2();
    let proof = prove(&ps, &public, &w, &mut seeded(4)).unwrap();
    let mut rng = Rng(4);
    for _ in 0..16 {
        let mut bad = public.clone();
        let lane = &mut if rng.u64() & 1 == 0 { &mut bad.y0[0] } else { &mut bad.y1[0] }[rng.u64() as usize % 4];
        *lane ^= 0xff << (8 * (rng.u64() % 8));
        assert!(no_panic(|| verify(&ps, &bad, &proof)).is_err());
    }
}

#[test]
fn zk_structure() {
    let ps = P(Variant::ZFree, 1, 12, 2048);
    let (public, w) = c2();
    let parse = |seed| parse_fixed(&ps, &prove(&ps, &public, &w, &mut seeded(seed)).unwrap()).unwrap().0;
    let (a, b) = (parse(1), parse(2));
    assert_ne!(a.root, b.root);
    let (ma, mb) = (masked_values(&a), masked_values(&b));
    assert_eq!(ma.len(), ps.shape.tau_prime);
    assert!(ma.iter().zip(&mb).all(|(x, y)| x != y));
    assert!(a.rs.s_hat.iter().zip(&b.rs.s_hat).all(|(x, y)| x != y));
}

fn holds(c: &Constraint, u: &[I]) -> bool {
    c.lhs(u) == c.rhs
}

/// Layers, merge, ring switching and linearization in one run: the trace is exactly tau' long and the
/// linearization's u_1..u_{m+1} are its last m + 1 entries.
#[test]
fn full_pipeline_trace_layout() {
    let run = honest_run(Variant::ZFree, 1, 12, 5);
    let (sh, ps) = (&run.sh, &run.ps);
    let (mut tp, mut ap) = (run.tr_p.clone(), run.alloc_p.clone());
    let opts = MergeOpts::default();
    let (mm, rho_w) = merge_prove(&mut tp, sh, &run.maps, &run.pts, &run.w_star, &run.t, &mut ap, &opts).unwrap();
    let packed = pack(sh, &run.w_star);
    let rm = rs_prove(&mut tp, sh, &run.w_star, &packed, &rho_w[4..], &run.t, &mut ap);
    assert_eq!(ap.used() + sh.m + 1, sh.tau_prime);
    let lm = lin_prove(&mut tp, &run.lay.mults, &run.t, &mut ap);
    assert_eq!(ap.used(), sh.tau_prime);
    let (mut tv, mut av) = (run.tr_v.clone(), run.alloc_v.clone());
    let mo = merge_verify(&mut tv, sh, &run.public, &run.maps, &run.lay, &mm, &mut av, &opts).unwrap();
    let rs = rs_verify(&mut tv, sh, &rm, mo.a_tilde, &mo.chat3, &mo.rho_w, &mut av).unwrap();
    assert_eq!(av.used() + sh.m + 1, sh.tau_prime);
    let forms = lin_verify(&mut tv, &run.lay.mults, &lm, &mut av).unwrap();
    assert_eq!(av.used(), sh.tau_prime);
    assert_eq!(tp.state(), tv.state());
    let last = sh.tau_prime - 1;
    assert!(forms[0].terms.iter().any(|&(k, _)| k as usize == last));
    for i in 0..sh.m {
        assert!(forms[1].terms.iter().any(|&(k, _)| k as usize == last - sh.m + i), "q'_{i}");
    }
    let cs = smallwood_keccak::linearize::lcs_statement(ps, &rs, &forms);
    let u = build_u(ps, &packed, &run.t);
    assert!(cs.iter().all(|c| holds(c, &u)));
    assert!(cs[2].coeffs.iter().any(|&(p, _)| p == trace_pos(ps, last, 0)));
}

#[test]
#[ignore = "lab: every Table 1 row, both variants, N = 2048"]
fn table1_rows() {
    for v in VARIANTS {
        for &(n, phi, _) in &TABLE1 {
            let ps = P(v, n, phi, 2048);
            let (public, w) = random_statement(n, &mut seeded(n as u64));
            ok(&ps, &public, &prove(&ps, &public, &w, &mut seeded(6)).unwrap());
        }
    }
}
