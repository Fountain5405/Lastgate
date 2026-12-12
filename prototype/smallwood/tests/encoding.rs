use p3_field::PrimeCharacteristicRing;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use sidecar::hash::{Digest, h2, hs, permute};
use sidecar::testgen::{random_tx, tx_with};
use sidecar::tx::{Public, Witness, input_rec};
use smallwood::OMEGA;
use smallwood::encoding::*;
use smallwood::field::F;

fn rng(seed: u64) -> StdRng {
    StdRng::seed_from_u64(seed)
}

fn rand_digest(r: &mut StdRng) -> Digest {
    core::array::from_fn(|_| F::from_u32(r.next_u32() % 1_000_000))
}

fn nnz(rows: &[Affine]) -> usize {
    rows.iter().map(|a| a.terms.len()).sum()
}

#[test]
fn counts_and_shape() {
    let e = encoding();
    for m in [&e.a_s, &e.a_q, &e.b_q, &e.e_m] {
        assert_eq!(m.len(), 1 << 14);
        for (x, row) in m.iter().enumerate() {
            assert!(row.terms.windows(2).all(|p| p[0].0 < p[1].0), "canonical row {x}");
            assert!(row.terms.iter().all(|t| t.1 != F::ZERO && (t.0 as usize) < OMEGA));
            if x >= 14_158 {
                assert!(row.terms.is_empty() && row.c == F::ZERO);
            }
        }
    }
    assert_eq!(nnz(&e.a_s), 276_940);
    assert_eq!(nnz(&e.a_q), 838);
    assert_eq!(nnz(&e.b_q), 9_030);
    assert_eq!(nnz(&e.e_m), 13_832);
    let mut r = rng(1);
    let (p, _) = random_tx(&mut r);
    let d = direct_constraints(&p);
    assert_eq!(d.len(), 52);
    assert_eq!(d.iter().map(|x| x.terms.len()).sum::<usize>(), 1_036);
    assert_eq!(e.a_s.iter().map(|a| a.terms.len()).max(), Some(84));
    for x in 0..13_320 {
        assert!(e.a_s[x].terms.iter().all(|t| (t.0 as usize) < 1430 + x), "row {x}");
    }
}

#[test]
fn symbolic_permutation_matches_real() {
    let mut r = rng(2);
    for _ in 0..20 {
        let x: [F; 16] = core::array::from_fn(|_| F::from_u32(r.next_u32() % 2_000_000_000));
        let xs: Vec<Affine> = x.iter().map(|v| Affine { terms: vec![], c: *v }).collect();
        let pi = (r.next_u32() % 90) as usize;
        let (ins, outs) = sym_perm(pi, &xs);
        assert_eq!(ins.len(), 148);
        let mut w = vec![F::ZERO; OMEGA];
        for g in 0..148 {
            let v = ins[g].eval(&w);
            w[1430 + 148 * pi + g] = v * v * v;
        }
        let got: Vec<F> = outs.iter().map(|o| o.eval(&w)).collect();
        assert_eq!(got, permute(x).to_vec());
    }
}

fn carries(w: &[F]) -> [i32; 3] {
    use p3_field::PrimeField32;
    core::array::from_fn(|j| {
        let b = |i: usize| w[1424 + 2 * j + i].as_canonical_u32() as i32;
        b(0) + 2 * b(1) - 2
    })
}

fn valid(p: &Public, wit: &Witness) -> Vec<F> {
    let w = build_w(p, wit);
    assert_eq!(w.len(), OMEGA);
    assert_eq!(first_failing(p, &w), None);
    w
}

#[test]
fn random_transactions_satisfy_all_rows() {
    let mut r = rng(3);
    for _ in 0..20 {
        let (p, wit) = random_tx(&mut r);
        valid(&p, &wit);
    }
}

fn extreme_cases() -> Vec<(Public, Witness)> {
    let mut r = rng(4);
    let pick = |r: &mut StdRng| -> u64 {
        let c = [0u64, 1, 0x7fff, 0x8000, 0xffff];
        (0..4).fold(0, |a, j| a | c[(r.next_u32() % 5) as usize] << (16 * j))
    };
    let mut out = Vec::new();
    for n in 0..120 {
        let (a0, a1) = (pick(&mut r), pick(&mut r));
        let total = a0 as u128 + a1 as u128;
        let fee = (pick(&mut r) as u128).min(total);
        let rest = total - fee;
        let o0 = (if n % 2 == 0 { pick(&mut r) as u128 } else { u64::MAX as u128 }).min(rest);
        let o1 = rest - o0;
        if o1 > u64::MAX as u128 {
            continue;
        }
        out.push(tx_with([a0, a1], [o0 as u64, o1 as u64], fee as u64, [n, u32::MAX - n], &mut r));
    }
    out
}

#[test]
fn extreme_amounts_and_all_carries() {
    let mut seen = [false; 4];
    for (p, wit) in extreme_cases() {
        let w = valid(&p, &wit);
        for k in carries(&w) {
            seen[(k + 2) as usize] = true;
        }
    }
    assert_eq!(seen, [true; 4], "carry values -2..1 seen");
}

#[test]
fn boundary_transactions_pass() {
    let mut r = rng(11);
    let (p, wit) = tx_with([0, u64::MAX], [u64::MAX, 0], 0, [0, u32::MAX], &mut r);
    valid(&p, &wit);
    let (p, wit) = tx_with([0, u64::MAX], [u64::MAX - 5, 0], 5, [0, u32::MAX], &mut r);
    valid(&p, &wit);
}

fn direct_failing(p: &Public, w: &[F]) -> Vec<usize> {
    direct_constraints(p)
        .iter()
        .enumerate()
        .filter(|(_, d)| d.terms.iter().fold(F::ZERO, |a, (i, k)| a + *k * w[*i as usize]) != d.rhs)
        .map(|(k, _)| k)
        .collect()
}

/// Every row x where aS^3 + aQ*bQ - e is nonzero.
fn failing_rows(w: &[F]) -> Vec<usize> {
    let [a_s, a_q, b_q, e] = row_vectors(w);
    (0..1 << 14).filter(|&x| a_s[x] * a_s[x] * a_s[x] + a_q[x] * b_q[x] != e[x]).collect()
}

/// Recompute every S-box output as the cube of its input form, in increasing row order.
fn refill(w: &mut [F]) {
    let e = encoding();
    for x in 0..13_320 {
        let v = e.a_s[x].eval(w);
        w[1430 + x] = v * v * v;
    }
}

/// Like `build_w` from the free entries on: also recomputes every swap difference d = bit * (sib - cur).
fn refill_all(w: &mut [F]) {
    let e = encoding();
    let m4 = [[2u32, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]];
    for pi in 0..90 {
        if pi < 84 && (6..38).contains(&(pi % 42)) {
            let (i, k) = (pi / 42, pi % 42 - 6);
            let ib = 632 * i;
            for j in 0..8 {
                let cur = (0..16).fold(F::ZERO, |a, c| {
                    let m = m4[j % 4][c % 4] * if j / 4 == c / 4 { 2 } else { 1 };
                    a + F::from_u32(m) * w[1430 + 148 * (pi - 1) + 132 + c]
                });
                w[ib + 376 + 8 * k + j] = w[ib + 88 + k] * (w[ib + 120 + 8 * k + j] - cur);
            }
        }
        for g in 0..148 {
            let v = e.a_s[148 * pi + g].eval(w);
            w[1430 + 148 * pi + g] = v * v * v;
        }
    }
}

fn broken(p: &Public, wit: &Witness) -> Option<Failing> {
    first_failing(p, &build_w(p, wit))
}

#[test]
fn broken_rules_are_caught() {
    let mut r = rng(7);
    let direct_in = |f: Option<Failing>, lo: usize, hi: usize, what: &str| match f {
        Some(Failing::Direct(k)) => assert!((lo..hi).contains(&k), "{what}: k = {k}"),
        other => panic!("{what}: {other:?}"),
    };
    let (p, mut wit) = random_tx(&mut r);
    wit.inputs[0].path[3] = rand_digest(&mut r);
    direct_in(broken(&p, &wit), 0, 8, "wrong path");
    let (p, mut wit) = random_tx(&mut r);
    wit.inputs[1].index ^= 1 << 9;
    direct_in(broken(&p, &wit), 16, 24, "wrong index");
    let (p, mut wit) = random_tx(&mut r);
    wit.inputs[0].s = rand_digest(&mut r);
    direct_in(broken(&p, &wit), 0, 8, "wrong secret");
    let (mut p, wit) = random_tx(&mut r);
    p.nf[1] = rand_digest(&mut r);
    direct_in(broken(&p, &wit), 24, 32, "wrong marker");
    let (mut p, wit) = random_tx(&mut r);
    p.nf[0] = sidecar::tx::nf(
        &sidecar::tx::mk(&wit.inputs[0].s),
        &input_rec(&wit.inputs[1]),
        wit.inputs[1].index,
    );
    direct_in(broken(&p, &wit), 8, 16, "marker of another record");
    let (p, mut wit) = random_tx(&mut r);
    wit.inputs[0].v += 1;
    direct_in(broken(&p, &wit), 0, 8, "altered amount");
    let (p, mut wit) = random_tx(&mut r);
    wit.outputs[1].v += 1;
    direct_in(broken(&p, &wit), 40, 48, "altered output");
    let (p, wit) = tx_with([10, 5], [7, 7], 2, [3, 4], &mut r);
    direct_in(broken(&p, &wit), 48, 52, "unbalanced");
    let (p, wit) = tx_with([5, 0], [u64::MAX, 6], 0, [3, 4], &mut r);
    direct_in(broken(&p, &wit), 48, 52, "balance mod 2^64");
    let (mut p, wit) = random_tx(&mut r);
    p.nf.swap(0, 1);
    direct_in(broken(&p, &wit), 8, 16, "swapped markers");
}

#[test]
fn path_tamper_hits_only_the_root_rows_of_that_input() {
    let mut r = rng(12);
    for (i, lo) in [(0usize, 0usize), (1, 16)] {
        let (p, mut wit) = random_tx(&mut r);
        wit.inputs[i].path[5][3] += F::ONE;
        let w = build_w(&p, &wit);
        match first_failing(&p, &w) {
            Some(Failing::Direct(k)) => assert!((lo..lo + 8).contains(&k), "input {i}: k = {k}"),
            other => panic!("input {i}: {other:?}"),
        }
        let bad = direct_failing(&p, &w);
        assert!(bad.iter().all(|k| (lo..lo + 8).contains(k)), "input {i}: {bad:?}");
    }
}

#[test]
fn bit_rows_bite_alone() {
    let mut r = rng(13);
    let (p, wit) = random_tx(&mut r);
    let w = valid(&p, &wit);
    // (witness index, bit row)
    let amounts = [(24 + 5, 5), (656 + 7, 96 + 7), (1280 + 3, 192 + 3), (1360 + 40, 256 + 40)];
    for (b, rr) in amounts {
        let mut w2 = w.clone();
        w2[b] = F::from_u32(2);
        refill_all(&mut w2);
        assert_eq!(failing_rows(&w2), vec![13_320 + rr], "amount bit at {b}");
    }
    // with d recomputed from the bit 2, the selection rows hold: only the bit row fails
    for (i, k) in [(0usize, 9usize), (1, 4)] {
        let b = 632 * i + 88 + k;
        let rr = if i == 0 { 64 + k } else { 96 + 64 + k };
        let mut w2 = w.clone();
        w2[b] = F::from_u32(2);
        refill_all(&mut w2);
        assert_eq!(failing_rows(&w2), vec![13_320 + rr], "index bit {b}");
    }
}

#[test]
fn selection_rows_bite_alone() {
    let mut r = rng(14);
    let (p, wit) = random_tx(&mut r);
    let w = valid(&p, &wit);
    // last level: cur_32 is not used by any selection row, so exactly one row fails
    for (i, j) in [(0usize, 3usize), (1, 6)] {
        let mut w2 = w.clone();
        w2[632 * i + 376 + 8 * 31 + j] += F::ONE;
        refill(&mut w2);
        assert_eq!(failing_rows(&w2), vec![13_646 + 256 * i + 8 * 31 + j], "input {i}");
    }
}

#[test]
fn carry_bit_rows_bite_alone() {
    let mut seen_c1 = [false; 2];
    for (p, wit) in extreme_cases().into_iter().take(40) {
        let w = valid(&p, &wit);
        for j in 0..3 {
            let (lo, hi) = (1424 + 2 * j, 1425 + 2 * j);
            let c1_was_zero = w[hi] == F::ZERO;
            seen_c1[c1_was_zero as usize] = true;
            let mut w2 = w.clone();
            w2[lo] += F::from_u32(2);
            w2[hi] -= F::ONE; // c0 + 2 c1 unchanged: every balance row still holds
            refill(&mut w2);
            assert_eq!(direct_failing(&p, &w2), Vec::<usize>::new());
            let (rl, rh) = (13_640 + 2 * j, 13_641 + 2 * j);
            // low row always fails (c0 + 2 is 2 or 3); the high row fails when c1 - 1 = -1
            let want = if c1_was_zero { vec![rl, rh] } else { vec![rl] };
            assert_eq!(failing_rows(&w2), want, "carry {j}");
        }
    }
    assert_eq!(seen_c1, [true; 2]);
}

#[test]
fn targeted_tampering() {
    let mut r = rng(9);
    let (p, wit) = random_tx(&mut r);
    let w = valid(&p, &wit);

    let mut q = p.clone();
    q.fee += 1;
    match first_failing(&q, &w) {
        Some(Failing::Direct(k)) => assert!((48..52).contains(&k), "k = {k}"),
        other => panic!("{other:?}"),
    }
    assert_eq!(public_words(&p).len(), 52);
    // direct rows are ordered root0, nf0, root1, nf1, out0, out1; a root word hits two rows
    for (grp, first) in [(0usize, 0usize), (1, 8), (2, 24), (3, 32), (4, 40)] {
        for off in 0..8 {
            let mut q = p.clone();
            let d = match grp {
                0 => &mut q.root,
                1 => &mut q.nf[0],
                2 => &mut q.nf[1],
                3 => &mut q.out_rec[0],
                _ => &mut q.out_rec[1],
            };
            d[off] += F::ONE;
            assert_eq!(first_failing(&q, &w), Some(Failing::Direct(first + off)), "{grp} {off}");
        }
    }
    // a change of msg alone is invisible to the rows
    let mut q = p.clone();
    q.msg[0] += F::ONE;
    assert_eq!(first_failing(&q, &w), None);

    let row = |w2: &[F]| matches!(first_failing(&p, w2), Some(Failing::Row(_)));
    let mut w2 = w.clone();
    w2[24 + 5] = F::from_u32(2);
    assert!(row(&w2));
    let mut w2 = w.clone();
    w2[24 + 5] += F::ONE; // bit 0 -> 1 or 1 -> 2 : either way a bit row or S-box row fails
    assert!(first_failing(&p, &w2).is_some());
    let mut w2 = w.clone();
    w2[632 + 376 + 3] += F::ONE;
    assert!(row(&w2));
    let mut w2 = w.clone();
    w2[1430 + 77] += F::ONE;
    assert!(row(&w2));
}

#[test]
fn public_words_equal_to_values() {
    let mut r = rng(5);
    let (p, _) = random_tx(&mut r);
    assert_eq!(public_words(&p), p.to_values());
}

#[test]
fn hash_helpers_agree_with_sidecar() {
    // sanity: the sidecar functions used above exist and behave
    let z = [F::ZERO; 8];
    assert_eq!(h2(&z, &z), permute([F::ZERO; 16])[..8]);
    assert_eq!(hs(1, &z).len(), 8);
}
