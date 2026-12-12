use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use sidecar::hash::F;
use sidecar::layout::{BAL, WIDTH};
use sidecar::prove::*;
use sidecar::testgen::{random_tx, tx_with};
use sidecar::trace::build_trace;
use sidecar::tx::*;

fn base(ext: Ext) -> Settings {
    Settings { ext, log_height: 7, log_blowup: 3, log_final_poly_len: 0, max_log_arity: 1, num_queries: 30,
               batch_pow_bits: 0, commit_pow_bits: 0, query_pow_bits: 8, ood_pow_bits: 0 }
}

fn rng() -> StdRng { StdRng::seed_from_u64(51) }

#[test]
fn hiding_floor_formula() {
    assert_eq!(base(Ext::D4).hiding_floor(), 76);
    assert_eq!(Settings { num_queries: 56, ..base(Ext::D8) }.hiding_floor(), 144);
}

#[test]
fn prove_refuses_below_hiding_floor() {
    let (p, w) = random_tx(&mut rng());
    let s = Settings { num_queries: 60, ..base(Ext::D8) };
    match prove_tx(&s, &p, &w) {
        Err(ProveError::HidingFloor { height: 128, needed: 152 }) => {}
        other => panic!("{other:?}"),
    }
}

#[test]
fn security_is_monotone_in_queries() {
    let bits = |q| security(&Settings { num_queries: q, ..base(Ext::D4) }).unique_decoding;
    assert!(bits(10) <= bits(20) && bits(20) <= bits(40), "{} {} {}", bits(10), bits(20), bits(40));
}

#[test]
fn garbage_is_rejected_without_panic() {
    let (p, _) = random_tx(&mut rng());
    let mut noise = vec![0u8; 1000];
    rng().fill_bytes(&mut noise);
    for ext in SUPPORTED_EXTS {
        let s = base(*ext);
        for bytes in [vec![], noise.clone(), vec![0u8; 100_000]] {
            assert!(matches!(verify_tx(&s, &p, &bytes), Verdict::Reject(_)), "{ext:?} {}", bytes.len());
        }
    }
}

#[test]
fn equal_markers_rejected_before_decoding() {
    let (mut p, _) = random_tx(&mut rng());
    p.nf[1] = p.nf[0];
    match verify_tx(&base(Ext::D4), &p, &[]) {
        Verdict::Reject(t) => assert!(t.contains("marker"), "{t}"),
        v => panic!("{v:?}"),
    }
}

fn valid(ext: Ext) -> (Settings, Public, Vec<u8>) {
    let (p, w) = random_tx(&mut rng());
    let s = base(ext);
    let proof = prove_tx(&s, &p, &w).unwrap();
    (s, p, proof)
}

#[test]
#[ignore = "lab: builds proofs"]
fn roundtrip_each_extension() {
    for ext in SUPPORTED_EXTS {
        let (s, p, proof) = valid(*ext);
        assert_eq!(verify_tx(&s, &p, &proof), Verdict::Accept, "{ext:?}");
    }
}

#[test]
#[ignore = "lab: builds proofs"]
fn roundtrip_heights() {
    for log_height in [8, 9] {
        let (p, w) = random_tx(&mut rng());
        let s = Settings { log_height, ..base(Ext::D4) };
        let proof = prove_tx(&s, &p, &w).unwrap();
        assert_eq!(verify_tx(&s, &p, &proof), Verdict::Accept, "{log_height}");
    }
}

#[test]
#[ignore = "lab: builds proofs"]
fn two_proofs_of_one_instance_differ() {
    let (p, w) = random_tx(&mut rng());
    let s = base(Ext::D4);
    assert_ne!(prove_tx(&s, &p, &w).unwrap(), prove_tx(&s, &p, &w).unwrap());
    assert_eq!(prove_tx_with_seed(&s, &p, &w, 9).unwrap(), prove_tx_with_seed(&s, &p, &w, 9).unwrap());
}

#[test]
#[ignore = "lab: builds proofs"]
fn wrong_public_inputs_rejected() {
    let (s, p, proof) = valid(Ext::D4);
    let one = F::ONE;
    let mut cases = Vec::new();
    let mut q = p.clone(); q.root[0] += one; cases.push(q);
    let mut q = p.clone(); q.nf[0][0] += one; cases.push(q);
    let mut q = p.clone(); q.out_rec[1][0] += one; cases.push(q);
    let mut q = p.clone(); q.fee += 1; cases.push(q);
    let mut q = p.clone(); q.msg[3] += one; cases.push(q);
    for (i, q) in cases.iter().enumerate() {
        assert!(matches!(verify_tx(&s, q, &proof), Verdict::Reject(_)), "case {i}");
    }
}

#[test]
#[ignore = "lab: builds proofs"]
fn wrong_settings_rejected() {
    let (s, p, proof) = valid(Ext::D4);
    let others = [
        Settings { num_queries: s.num_queries + 1, ..s.clone() },
        Settings { log_blowup: s.log_blowup + 1, ..s.clone() },
        Settings { ext: Ext::D8, ..s.clone() },
        Settings { log_height: 8, ..s.clone() },
    ];
    for o in &others {
        assert!(matches!(verify_tx(o, &p, &proof), Verdict::Reject(_)), "{o:?}");
    }
}

#[test]
#[ignore = "lab: builds proofs"]
fn truncated_proof_rejected() {
    let (s, p, proof) = valid(Ext::D4);
    for cut in [proof.len() / 2, proof.len() - 1] {
        assert!(matches!(verify_tx(&s, &p, &proof[..cut]), Verdict::Reject(_)), "{cut}");
    }
}

#[cfg(not(debug_assertions))]
type Mutation = (&'static str, fn(&mut StdRng) -> (Public, Witness));

#[cfg(not(debug_assertions))]
fn digest(r: &mut StdRng) -> [F; 8] { core::array::from_fn(|_| F::from_u32(r.next_u32() % 1_000_000)) }

#[cfg(not(debug_assertions))]
#[test]
#[ignore = "lab: builds proofs"]
fn invalid_witness_gives_no_accepted_proof() {
    let table: [Mutation; 10] = [
        ("wrong_path", |r| { let (p, mut w) = random_tx(r); w.inputs[0].path[3] = digest(r); (p, w) }),
        ("wrong_index", |r| { let (p, mut w) = random_tx(r); w.inputs[1].index ^= 1 << 9; (p, w) }),
        ("wrong_secret", |r| { let (p, mut w) = random_tx(r); w.inputs[0].s = digest(r); (p, w) }),
        ("wrong_marker", |r| { let (mut p, w) = random_tx(r); p.nf[1] = digest(r); (p, w) }),
        ("marker_of_another_record", |r| {
            let (mut p, w) = random_tx(r);
            p.nf[0] = nf(&mk(&w.inputs[0].s), &input_rec(&w.inputs[1]), w.inputs[1].index);
            (p, w)
        }),
        ("altered_amount", |r| { let (p, mut w) = random_tx(r); w.inputs[0].v += 1; (p, w) }),
        ("altered_output", |r| { let (p, mut w) = random_tx(r); w.outputs[1].v += 1; (p, w) }),
        ("unbalanced", |r| tx_with([10, 5], [7, 7], 2, [3, 4], r)),
        ("balance_only_mod_2_64", |r| tx_with([5, 0], [u64::MAX, 6], 0, [3, 4], r)),
        ("swapped_markers", |r| { let (mut p, w) = random_tx(r); p.nf.swap(0, 1); (p, w) }),
    ];
    let s = base(Ext::D4);
    for (name, make) in table {
        let (p, w) = make(&mut StdRng::seed_from_u64(1));
        let trace = build_trace(&p, &w, s.log_height);
        if let Ok(bytes) = prove_trace_with_seed(&s, &p, trace, 3) {
            assert!(matches!(verify_tx(&s, &p, &bytes), Verdict::Reject(_)), "{name}");
        }
    }
}

#[test]
#[ignore = "lab: builds proofs"]
fn same_leaf_twice_rejected_by_verifier() {
    let (mut p, mut w) = tx_with([9, 9], [9, 9], 0, [3, 4], &mut rng());
    w.inputs[1] = w.inputs[0].clone();
    p.nf[1] = p.nf[0];
    let s = base(Ext::D4);
    let trace = build_trace(&p, &w, s.log_height);
    let bytes = prove_trace_with_seed(&s, &p, trace, 3).expect("the proof exists");
    assert!(matches!(verify_tx(&s, &p, &bytes), Verdict::Reject(_)));
}

#[test]
#[ignore = "lab: builds proofs"]
fn security_of_proof_matches_security() {
    let (s, _, proof) = valid(Ext::D4);
    let a = security(&s);
    let b = security_of_proof(&s, &proof).expect("decodes");
    assert_eq!((a.unique_decoding, a.list_decoding, a.conjectured), (b.unique_decoding, b.list_decoding, b.conjectured));
}

/// 2^bits <= p^degree < 2^(bits + 1), by exact multiplication of the field order.
fn bits_of_power(p: u32, degree: usize) -> usize {
    let mut limbs = vec![1u64]; // little-endian base 2^32
    for _ in 0..degree {
        let mut carry = 0u64;
        for l in limbs.iter_mut() {
            let v = *l * p as u64 + carry;
            *l = v & 0xffff_ffff;
            carry = v >> 32;
        }
        if carry > 0 { limbs.push(carry); }
    }
    32 * (limbs.len() - 1) + (63 - limbs.last().unwrap().leading_zeros() as usize)
}

#[test]
fn field_bits_are_the_floor_of_degree_times_log2_p() {
    let p = F::ORDER_U32;
    for (ext, bits) in [(Ext::D4, 123), (Ext::D5, 154), (Ext::D8, 247)] {
        assert_eq!(ext.field_bits(), bits, "{ext:?}");
        assert_eq!(bits_of_power(p, ext.degree()), bits, "{ext:?}");
    }
}

#[test]
fn settings_with_unsupported_height_are_rejected_not_panicked() {
    let (p, _) = random_tx(&mut rng());
    for log_height in [0, 6, 10, 64] {
        let s = Settings { log_height, ..base(Ext::D4) };
        for bytes in [vec![], vec![0u8; 1000]] {
            assert!(matches!(verify_tx(&s, &p, &bytes), Verdict::Reject(_)), "{log_height}");
        }
    }
}

/// Two copies of a trace, one under the other (256 rows).
fn doubled(t: &RowMajorMatrix<F>, carry_balance: bool) -> RowMajorMatrix<F> {
    let mut v = t.values.clone();
    v.extend_from_slice(&t.values);
    if carry_balance {
        for r in 128..256 { for j in 0..4 { v[r * WIDTH + BAL + j] += t.values[127 * WIDTH + BAL + j]; } }
    }
    RowMajorMatrix::new(v, WIDTH)
}

#[test]
fn prove_refuses_a_trace_of_the_wrong_shape() {
    let (p, w) = random_tx(&mut rng());
    let s = base(Ext::D4);
    let t = build_trace(&p, &w, 7);
    let tall = doubled(&t, false);
    match prove_trace_with_seed(&s, &p, tall, 1) {
        Err(ProveError::WrongHeight { expected: 128, got: 256 }) => {}
        other => panic!("{other:?}"),
    }
    match prove_trace_with_seed(&Settings { log_height: 8, ..s.clone() }, &p, t.clone(), 1) {
        Err(ProveError::WrongHeight { expected: 256, got: 128 }) => {}
        other => panic!("{other:?}"),
    }
    let narrow = RowMajorMatrix::new(vec![F::ZERO; 128 * 5], 5);
    match prove_trace_with_seed(&s, &p, narrow, 1) {
        Err(ProveError::WrongWidth { expected: 197, got: 5 }) => {}
        other => panic!("{other:?}"),
    }
}

#[test]
#[ignore = "lab: builds proofs"]
fn proof_at_double_height_is_rejected() {
    // Two copies of a valid trace: the repaired table accepts it, so only the height check stops it.
    let (p, w) = random_tx(&mut rng());
    let s = base(Ext::D4);
    let tall = doubled(&build_trace(&p, &w, 7), false);
    let bytes = prove_trace_unchecked_height_with_seed(&s, &p, tall, 1).expect("the proof exists");
    match verify_tx(&s, &p, &bytes) {
        Verdict::Reject(t) => assert!(t.contains("height"), "{t}"),
        v => panic!("{v:?}"),
    }
}

#[test]
#[ignore = "lab: builds proofs"]
fn unbalanced_proof_at_double_height_is_rejected() {
    // inputs 3 and 0, outputs 0 and 0, fee 6: the review's counterexample (layout section 9)
    let (mut p, w) = tx_with([3, 0], [0, 0], 3, [3, 4], &mut rng());
    let t = build_trace(&p, &w, 7);
    p.fee = 6;
    assert_eq!(check(&p, &w), Err(Violation::Unbalanced));
    let s = base(Ext::D4);
    if let Ok(bytes) = prove_trace_unchecked_height_with_seed(&s, &p, doubled(&t, true), 1) {
        assert!(matches!(verify_tx(&s, &p, &bytes), Verdict::Reject(_)));
    }
}
