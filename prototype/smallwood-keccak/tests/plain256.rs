//! The plain mode: D3a's statement with challenges in K256 (D3b spec 11, 3.3-3.5, 3.9, 3.10, 8.4, C.4, C.6).
mod common;
mod d3b;
use common::{P, Rng, c2, no_panic, seeded, stmt};
use d3b::{accepted_seq256, masked_values, mle256, ok_plain, pp, rank256, rk256};
use smallwood_keccak::error::{ProveError, Reject};
use smallwood_keccak::field::{Ext, K256, eq_eval, eq_table};
use smallwood_keccak::layer::{Points, w_top_tilde};
use smallwood_keccak::layout::{PublicParts, Side, b_in, b_out, pack, parts_tilde, round_constant_slots, sel, trace, w_star_ext, witness_bits};
use smallwood_keccak::lcs::trace_pos;
use smallwood_keccak::merge::{a_table, a_tilde, chi_vectors, tail_accepts};
use smallwood_keccak::params::{ParamError, Variant};
use smallwood_keccak::proof::{Proof, parse_fixed_ext};
use smallwood_keccak::prover::{AttemptLog, ProverHooks, prove_plain_with_hooks_TEST_ONLY};
use smallwood_keccak::ringswitch::{h_table, lam_rs, s_hat, sshat};
use smallwood_keccak::{inspect_plain, prove, prove_plain, verify, verify_plain};

const VARIANTS: [Variant; 2] = [Variant::ZFree, Variant::ZCommitted];

#[test]
fn kat_statement_plain() {
    for v in VARIANTS {
        let ps = pp(v, 1, 12, 2048);
        let (public, w) = c2();
        let proof = prove_plain(&ps, &public, &w, &mut seeded(1)).unwrap();
        ok_plain(&ps, &public, &proof);
        for bit in [0usize, 255] {
            let mut bad = public.clone();
            bad.y1[0][bit / 64] ^= 1 << (bit % 64);
            assert_eq!(prove_plain(&ps, &bad, &w, &mut seeded(1)), Err(ProveError::InvalidWitness), "{v:?} bit {bit}");
            assert!(no_panic(|| verify_plain(&ps, &bad, &proof)).is_err(), "{v:?} bit {bit}");
        }
    }
}

#[test]
fn round_trip_shapes() {
    for (n, phi) in [(2, 12), (1, 1), (1, 24), (3, 3)] {
        let ps = pp(Variant::ZFree, n, phi, 512);
        let (public, w) = stmt(n, n as u64 * 100 + phi as u64);
        ok_plain(&ps, &public, &prove_plain(&ps, &public, &w, &mut seeded(3)).unwrap());
    }
}

#[test]
fn widths_256() {
    let ps = pp(Variant::ZFree, 1, 12, 2048);
    let sh = ps.shape;
    let (public, w) = c2();
    let proof = prove_plain(&ps, &public, &w, &mut seeded(1)).unwrap();
    let (p, rest) = parse_fixed_ext::<K256>(&ps, &proof).unwrap();
    assert_eq!(p.rs.s_hat.len(), 16);
    assert_eq!(p.rs.rounds.len(), sh.l_star as usize);
    assert_eq!(p.q.len(), ps.d_q() + 1);
    let info = inspect_plain(&ps, &public, &proof).unwrap();
    assert_eq!(rest.len(), 32 * info.a_mt);
    assert_eq!(proof.len(), ps.fixed_len() + 32 * info.a_mt);
    // the widths of the mode
    assert_eq!((sh.mask_bits, ps.eta(), ps.n_m(), <K256 as Ext>::KAPPA, <K256 as Ext>::SIGMA), (256, 16, 32, 8, 8));
    // w*: bit 255 of masks[v] at 16 * 255 + v, w from 4096
    let mut rng = Rng(11);
    let tr = trace(&public, &w);
    let bits = witness_bits(&sh, &tr);
    let masks: [K256; 16] = std::array::from_fn(|_| rk256(&mut rng));
    let ws = w_star_ext::<K256>(&sh, &bits, &masks);
    for v in 0..16 {
        for x in [0, 127, 128, 254, 255] {
            assert_eq!(ws[16 * x + v], masks[v].bit(x), "x {x} v {v}");
        }
    }
    assert_eq!(&ws[4096..4096 + sh.omega_f], &bits[..]);
    assert!(ws[4096 + sh.omega_f..].iter().all(|&b| !b));
    // s_hat and sshat
    let tail = accepted_seq256(&mut rng, sh.l_star as usize);
    let sh_hat = s_hat(&ws, sh.l_star, &tail);
    let ss = sshat(&sh_hat);
    assert_eq!(ss.len(), 256);
    // h with 8 coordinates of r'' against the definition
    let r2: Vec<K256> = (0..8).map(|_| rk256(&mut rng)).collect();
    let h = h_table(&tail, &r2);
    let et = eq_table(&tail);
    for x in (0..1usize << tail.len()).step_by(37) {
        let want = (0..256usize).filter(|&u| et[x].bit(u)).fold(K256::ZERO, |a, u| {
            let ub: Vec<K256> = (0..8).map(|j| if u >> j & 1 == 1 { K256::ONE } else { K256::ZERO }).collect();
            a + eq_eval(&ub, &r2)
        });
        assert_eq!(h[x], want, "x {x}");
    }
    // trace elements: 16 coordinates each
    for k in [0, 1, 7] {
        assert_eq!(trace_pos(&ps, k, 15), sh.omega_i + 16 * k + 15);
    }
}

#[test]
fn masks_span_k256() {
    let ps = pp(Variant::ZFree, 1, 12, 2048);
    let sh = ps.shape;
    assert_eq!(sh.l_star, 11);
    let (public, w) = c2();
    let bits = witness_bits(&sh, &trace(&public, &w));
    let mut rng = Rng(12);
    let tail = accepted_seq256(&mut rng, 11);
    let s0: Vec<K256> = (0..300)
        .map(|_| {
            let masks: [K256; 16] = std::array::from_fn(|_| rk256(&mut rng));
            s_hat(&w_star_ext::<K256>(&sh, &bits, &masks), sh.l_star, &tail)[0]
        })
        .collect();
    let diffs: Vec<K256> = s0.iter().map(|&s| s + s0[0]).collect();
    assert_eq!(K256::rank_f2(&diffs), 256);
}

#[test]
fn c4_at_k256() {
    let mut rng = Rng(13);
    for v in VARIANTS {
        let ps = pp(v, 3, 3, 2048);
        let sh = ps.shape;
        let (public, w) = stmt(3, 13);
        let parts = PublicParts::d3a(&public);
        let (bi, bo) = (b_in(&sh, &public), b_out(&sh, &public));
        let cs = [0, sh.d - 1].map(|j| round_constant_slots(&sh, j));
        let (ls, lw) = (sh.l_slots() as usize, sh.l_w as usize);
        let tr = trace(&public, &w);
        let bits = witness_bits(&sh, &tr);
        let masks: [K256; 16] = std::array::from_fn(|_| rk256(&mut rng));
        let ws = w_star_ext::<K256>(&sh, &bits, &masks);
        let packed = pack(&sh, &ws);
        let maps = smallwood_keccak::layout::affine_maps(&sh);
        let l = sh.l_z as usize + 11;
        assert_eq!(l, ls);
        for _ in 0..100 {
            let rho: Vec<K256> = (0..ls).map(|_| rk256(&mut rng)).collect();
            for (c, j) in cs.iter().zip([0, sh.d - 1]) {
                assert_eq!(smallwood_keccak::layout::c_tilde(&sh, j, &rho), mle256(c, &rho));
            }
            assert_eq!(parts_tilde(&sh, &parts, Side::Out, &rho), mle256(&bo, &rho));
            assert_eq!(parts_tilde(&sh, &parts, Side::In, &rho), mle256(&bi, &rho));
            let r: Vec<K256> = (0..ls).map(|_| rk256(&mut rng)).collect();
            let want = if v == Variant::ZCommitted {
                eq_eval(&rho, &r)
            } else {
                let (er, ed) = (eq_table(&r), eq_table(&rho));
                (0..1 << ls).filter(|&b| sel(&sh, b)).fold(K256::ZERO, |a, b| a + er[b] * ed[b])
            };
            assert_eq!(w_top_tilde(&sh, &rho, &r), want);
            // ring switching
            let tail: Vec<K256> = (0..sh.l_star).map(|_| rk256(&mut rng)).collect();
            let (r2, rs): (Vec<K256>, Vec<K256>) = ((0..8).map(|_| rk256(&mut rng)).collect(), (0..sh.l_star).map(|_| rk256(&mut rng)).collect());
            let h = h_table(&tail, &r2);
            let e = eq_table(&rs);
            assert_eq!(lam_rs(&tail, &r2, &rs), h.iter().zip(&e).fold(K256::ZERO, |a, (&x, &y)| a + x * y));
            let ss = sshat(&s_hat(&ws, sh.l_star, &tail));
            let lhs = packed.iter().zip(&h).fold(K256::ZERO, |a, (&w, &x)| a + <K256 as Ext>::mul_i(x, w));
            let eu = eq_table(&r2);
            let rhs = ss.iter().zip(&eu).fold(K256::ZERO, |a, (&x, &y)| a + <K256 as Ext>::mul_i(y, x));
            assert_eq!(lhs, rhs);
            // a~
            let pts = Points::<K256> { rho_d: (0..ls).map(|_| rk256(&mut rng)).collect(), rho_0: (0..ls).map(|_| rk256(&mut rng)).collect(), lam_0: rk256(&mut rng) };
            let gamma = [rk256(&mut rng), rk256(&mut rng)];
            let rho_w: Vec<K256> = (0..lw).map(|_| rk256(&mut rng)).collect();
            let table = a_table(&sh, &maps, gamma, &pts);
            let ew = eq_table(&rho_w);
            assert_eq!(a_tilde(&sh, &maps, gamma, &pts, &rho_w), table.iter().zip(&ew).fold(K256::ZERO, |a, (&x, &y)| a + x * y));
            assert!(table[..4096].iter().all(|&x| x == K256::ZERO));
        }
    }
}

#[test]
fn crafted_vectors_k256() {
    let mut rng = Rng(14);
    for r1 in [K256::ZERO, K256::ONE] {
        assert!(!tail_accepts(&[], r1));
        assert!(K256::rank_f2(&chi_vectors(&[r1])) < 2);
    }
    let r1 = accepted_seq256(&mut rng, 1)[0];
    assert!(!tail_accepts(&[r1], r1));
    assert!(K256::rank_f2(&chi_vectors(&[r1, r1])) < 4);
    let p7 = accepted_seq256(&mut rng, 7);
    for &rj in &p7 {
        let r: Vec<K256> = p7.iter().copied().chain([rj]).collect();
        assert!(!tail_accepts(&p7, rj));
        assert!(rank256(&r) < 256);
    }
    for i in [9, 12] {
        let p = accepted_seq256(&mut rng, i - 1);
        let r: Vec<K256> = p.iter().copied().chain([K256::ONE]).collect();
        assert!(!tail_accepts(&p, K256::ONE));
        assert_eq!(rank256(&r), 0);
    }
    for len in [11, 15] {
        for _ in 0..20 {
            assert_eq!(rank256(&accepted_seq256(&mut rng, len)), 256);
        }
    }
}

#[test]
fn param_and_public_gate_plain() {
    let (public, w) = stmt(2, 9);
    let (d3a, plain) = (P(Variant::ZFree, 2, 12, 2048), pp(Variant::ZFree, 2, 12, 2048));
    let junk = vec![0u8; 100];
    let nc = ParamError::NotCanonical;
    assert_eq!(no_panic(|| verify_plain(&d3a, &public, &junk)), Err(Reject::Params(nc.clone())));
    assert_eq!(no_panic(|| verify(&plain, &public, &junk)), Err(Reject::Params(nc.clone())));
    assert_eq!(no_panic(|| prove_plain(&d3a, &public, &w, &mut seeded(1))), Err(ProveError::Params(nc.clone())));
    assert_eq!(no_panic(|| prove(&plain, &public, &w, &mut seeded(1))), Err(ProveError::Params(nc)));
    assert!(inspect_plain(&d3a, &public, &junk).is_none());
    let short = smallwood_keccak::Public { y0: public.y0[..1].to_vec(), y1: public.y1[..1].to_vec() };
    assert_eq!(no_panic(|| verify_plain(&plain, &short, &junk)), Err(Reject::Public));
    assert_eq!(no_panic(|| prove_plain(&plain, &short, &w, &mut seeded(1))), Err(ProveError::Public));
    assert!(inspect_plain(&plain, &short, &junk).is_none());
}

#[test]
fn zk_structure_plain() {
    let ps = pp(Variant::ZFree, 1, 12, 2048);
    let (public, w) = c2();
    let parsed: Vec<Proof<K256>> = [1, 2].map(|s| parse_fixed_ext::<K256>(&ps, &prove_plain(&ps, &public, &w, &mut seeded(s)).unwrap()).unwrap().0).into();
    let (a, b) = (&parsed[0], &parsed[1]);
    let (ma, mb) = (masked_values(a), masked_values(b));
    assert_eq!(ma.len(), ps.shape.tau_prime);
    assert!(ma.iter().zip(&mb).all(|(x, y)| x != y));
    assert!(a.rs.s_hat.iter().zip(&b.rs.s_hat).all(|(x, y)| x != y));
    assert_ne!(a.decs_root(), b.decs_root());
}

#[test]
fn restart_round_trip_plain() {
    let ps = pp(Variant::ZFree, 1, 12, 2048);
    let (public, w) = c2();
    let log = AttemptLog::default();
    let hooks = ProverHooks { force_restarts: 2, attempt_log: Some(log.clone()), ..Default::default() };
    let (restarted, n) = prove_plain_with_hooks_TEST_ONLY(&ps, &public, &w, &mut seeded(5), &hooks).unwrap();
    assert_eq!(n, 2);
    d3b::assert_fresh_attempts(&log, 3);
    ok_plain(&ps, &public, &restarted);
    let (plain, n0) = prove_plain_with_hooks_TEST_ONLY(&ps, &public, &w, &mut seeded(5), &ProverHooks::default()).unwrap();
    assert_eq!(n0, 0);
    let ((a, _), (b, _)) = (parse_fixed_ext::<K256>(&ps, &restarted).unwrap(), parse_fixed_ext::<K256>(&ps, &plain).unwrap());
    assert!(masked_values(&a).iter().zip(&masked_values(&b)).all(|(x, y)| x != y));
    assert!(a.rs.s_hat.iter().zip(&b.rs.s_hat).all(|(x, y)| x != y));
}

#[test]
#[ignore = "lab: every Table 1 row at GF(2^256), z-free, N = 2048"]
fn table1_rows_256() {
    for (n, phi, _) in smallwood_keccak::params::TABLE1 {
        let ps = pp(Variant::ZFree, n, phi, 2048);
        let (public, w) = stmt(n, 1);
        ok_plain(&ps, &public, &prove_plain(&ps, &public, &w, &mut seeded(1)).unwrap());
    }
}
