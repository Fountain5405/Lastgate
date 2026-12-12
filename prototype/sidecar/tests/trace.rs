use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;
use rand::rngs::StdRng;
use rand::SeedableRng;
use sidecar::hash::{F, hs, limbs, permute};
use sidecar::layout::*;
use sidecar::testgen::{random_tx, tx_with};
use sidecar::trace::{build_trace, build_trace_limbs};
use sidecar::tx::*;

fn rng() -> StdRng { StdRng::seed_from_u64(11) }

fn cell(m: &RowMajorMatrix<F>, r: usize, c: usize) -> F { m.values[r * WIDTH + c] }

fn digest_at(m: &RowMajorMatrix<F>, r: usize) -> [F; 8] { core::array::from_fn(|j| cell(m, r, out_col(j))) }

fn assert_permutation_rows(m: &RowMajorMatrix<F>) {
    assert_eq!(m.values.len() % WIDTH, 0);
    for r in 0..m.values.len() / WIDTH {
        let inp: [F; 16] = core::array::from_fn(|j| cell(m, r, in_col(j)));
        let out: [F; 16] = core::array::from_fn(|j| cell(m, r, out_col(j)));
        assert_eq!(permute(inp), out, "row {r}");
    }
}

#[test]
fn p_width_matches_library() {
    assert_eq!(p3_poseidon2_air::num_cols::<16, 3, 0, 4, 20>(), P_WIDTH);
    assert_eq!(P_WIDTH + 8 + 8 + 2 + 1 + 4 + 6 + 4, WIDTH);
    assert_eq!((G1, G2, A_LO, A_HI, BIT, V, C, BAL), (164, 172, 180, 181, 182, 183, 187, 193));
}

#[test]
fn selector_table_shape() {
    // counts for two input and two output sections, from layout section 5
    let counts = [12, 12, 6, 14, 64, 4, 2, 2, 76, 2, 2, 70, 2, 2, 82, 32, 32, 2, 4, 64, 4, 4, 2, 1, 1, 1, 1, 1, 1];
    assert_eq!(counts.len(), NUM_SELECTORS);
    let s = selectors(7);
    assert_eq!(s.len(), NUM_SELECTORS);
    for (i, col) in s.iter().enumerate() {
        assert_eq!(col.len(), 128);
        assert_eq!(col.iter().filter(|x| **x != F::ZERO).count(), counts[i], "selector {i}");
        if i != SEL_ROW_LAST { assert!(col[120..].iter().all(|x| *x == F::ZERO), "selector {i} on padding"); }
    }
    assert_eq!((NUM_SELECTORS, SEL_ROW_FIRST, SEL_ROW_LAST), (29, 27, 28));
    assert_eq!((s[SEL_ROW_FIRST][0], s[SEL_ROW_LAST][127]), (F::ONE, F::ONE));
    let s8 = selectors(8);
    for (i, (a, b)) in s.iter().zip(&s8).enumerate() {
        assert_eq!(b.len(), 256);
        if i == SEL_ROW_LAST { continue; }
        assert_eq!(a[..], b[..128]);
        assert!(b[128..].iter().all(|x| *x == F::ZERO));
    }
    // the last-row selector marks row N - 1 of its own height only
    assert_eq!(s8[SEL_ROW_LAST].iter().position(|x| *x != F::ZERO), Some(255));
    assert_eq!(s8[SEL_ROW_LAST].iter().filter(|x| **x != F::ZERO).count(), 1);
    assert_eq!(selectors(9)[0].len(), 512);
    // spot values
    assert_eq!(s[SEL_TAGVAL][42 + 38], F::from_u32(2));
    assert_eq!(s[SEL_TAGVAL][84 + 18], F::from_u32(4));
    assert_eq!(s[SEL_W_LO][6 + 15], F::from_u32(1 << 15));
    assert_eq!(s[SEL_W_HI][42 + 6 + 31], F::from_u32(1 << 15));
    assert_eq!(s[SEL_W_HI][6 + 16], F::ONE);
    assert_eq!((s[SEL_BAL][4], s[SEL_BAL][84 + 1]), (F::ONE, -F::ONE));
    assert_eq!(s[SEL_IS_NF1][42 + 41], F::ONE);
    assert_eq!(s[SEL_IS_OUT1][84 + 18 + 2], F::ONE);
    assert_eq!(s[SEL_IS_ROOT][37], F::ONE);
}

#[test]
#[should_panic]
fn selectors_reject_other_heights() { selectors(6); }

#[test]
fn every_row_is_the_reference_permutation() {
    let (p, w) = random_tx(&mut rng());
    for lh in [7, 8] {
        let m = build_trace(&p, &w, lh);
        assert_eq!(m.values.len(), WIDTH << lh);
        assert_permutation_rows(&m);
    }
}

#[test]
fn digests_land_where_the_layout_says() {
    let (p, w) = random_tx(&mut rng());
    let m = build_trace(&p, &w, 7);
    for i in 0..2 {
        let b = 42 * i;
        assert_eq!(digest_at(&m, b + 5), input_rec(&w.inputs[i]));
        assert_eq!(digest_at(&m, b + 37), p.root);
        assert_eq!(digest_at(&m, b + 41), p.nf[i]);
        assert_eq!(digest_at(&m, b), ak(&w.inputs[i].s));
        assert_eq!(digest_at(&m, 84 + 18 * i + 2), p.out_rec[i]);
    }
    // a digest cell agrees with a hand-written NF message
    assert_eq!(digest_at(&m, 41), hs(5, &{
        let mut v = Vec::new();
        v.extend_from_slice(&mk(&w.inputs[0].s));
        v.extend_from_slice(&input_rec(&w.inputs[0]));
        v.extend_from_slice(&[F::from_u32(w.inputs[0].index & 0xffff), F::from_u32(w.inputs[0].index >> 16)]);
        v.extend_from_slice(&[F::ZERO; 6]);
        v
    }));
}

#[test]
fn registers_and_accumulators() {
    let (p, w) = random_tx(&mut rng());
    let m = build_trace(&p, &w, 7);
    for i in 0..2 {
        let (b, n) = (42 * i, &w.inputs[i]);
        let rec = input_rec(n);
        for t in 0..42 {
            for j in 0..8 {
                let g1 = if t <= 38 { n.s[j] } else { F::ZERO };
                let g2 = if (5..=40).contains(&t) { rec[j] } else { F::ZERO };
                assert_eq!((cell(&m, b + t, G1 + j), cell(&m, b + t, G2 + j)), (g1, g2), "row {t}");
            }
        }
        assert_eq!(cell(&m, b + 41, A_LO), F::from_u32(n.index & 0xffff));
        assert_eq!(cell(&m, b + 41, A_HI), F::from_u32(n.index >> 16));
        assert_eq!((cell(&m, b, A_LO), cell(&m, b + 6, A_LO), cell(&m, b + 42 - 1, BIT)), (F::ZERO, F::ZERO, F::ZERO));
        for k in 0..32 {
            assert_eq!(cell(&m, b + 6 + k, BIT), F::from_u32((n.index >> k) & 1));
        }
        for j in 0..4 {
            assert_eq!(cell(&m, b + 4, V + j), limbs(n.v)[j]);
            assert_eq!(cell(&m, b + 20, V + j), F::ZERO);
            assert_eq!(cell(&m, b + 4, in_col(j)), limbs(n.v)[j]);
        }
        let o = &w.outputs[i];
        for j in 0..4 {
            assert_eq!(cell(&m, 84 + 18 * i + 1, V + j), limbs(o.v)[j]);
            assert_eq!(cell(&m, 84 + 18 * i + 17, V + j), F::ZERO);
        }
    }
    let last = 127;
    for j in 0..4 {
        let i: F = (0..2).map(|i| limbs(w.inputs[i].v)[j]).sum();
        let o: F = (0..2).map(|i| limbs(w.outputs[i].v)[j]).sum();
        assert_eq!(cell(&m, last, BAL + j), i - o);
        assert_eq!(cell(&m, 0, BAL + j), F::ZERO);
    }
}

#[test]
fn trace_satisfies_the_selector_lines() {
    let mut r = rng();
    let mut cases = vec![random_tx(&mut r), random_tx(&mut r), random_tx(&mut r)];
    cases.push(tx_with([0, u64::MAX], [u64::MAX, 0], 0, [0, u32::MAX], &mut r));
    cases.push(tx_with([u64::MAX, u64::MAX], [u64::MAX, u64::MAX], 0, [1, 2], &mut r));
    cases.push(tx_with([0, 0], [0, 0], 0, [1, 2], &mut r));
    for (p, w) in &cases {
        for lh in [7, 8] {
            let m = build_trace(p, w, lh);
            let n = 1usize << lh;
            let s = selectors(lh);
            let g = |c: usize, r: usize| cell(&m, r, c);
            let z = |x: F, what: &str, t: usize| assert_eq!(x, F::ZERO, "{what} at row {t}");
            let pubv = p.to_values();
            for t in 0..n {
                let sv = |i: usize| s[i][t];
                let (inn, out) = (|j: usize| g(in_col(j), t), |j: usize| g(out_col(j), t));
                z(g(BIT, t) * (g(BIT, t) - F::ONE), "bit", t);
                for j in 0..6 { z(g(C + j, t) * (g(C + j, t) - F::ONE), "c bool", t); }
                z(sv(SEL_START) * inn(8) - sv(SEL_TAGVAL), "tag", t);
                for j in 0..7 { z(sv(SEL_START) * inn(9 + j), "cap zero", t); }
                for j in 0..4 { z(sv(SEL_ZERO_HI) * inn(4 + j), "zero_hi", t); }
                for j in 0..6 { z(sv(SEL_ZERO_FROM2) * inn(2 + j), "zero_from2", t); }
                z(sv(SEL_SEC_FIRST) * g(A_LO, t), "sec_first lo", t);
                z(sv(SEL_SEC_FIRST) * g(A_HI, t), "sec_first hi", t);
                z(sv(SEL_IDX_USE) * (inn(0) - g(A_LO, t)), "idx lo", t);
                z(sv(SEL_IDX_USE) * (inn(1) - g(A_HI, t)), "idx hi", t);
                for j in 0..8 {
                    z(sv(SEL_G1_LOAD) * (g(G1 + j, t) - inn(j)), "g1 load", t);
                    z(sv(SEL_G1_USE) * (inn(j) - g(G1 + j, t)), "g1 use", t);
                    z(sv(SEL_G2_LOAD) * (g(G2 + j, t) - out(j)), "g2 load", t);
                    z(sv(SEL_G2_USE) * (inn(j) - g(G2 + j, t)), "g2 use", t);
                    z(sv(SEL_IS_ROOT) * (out(j) - pubv[j]), "root", t);
                    z(sv(SEL_IS_NF0) * (out(j) - pubv[8 + j]), "nf0", t);
                    z(sv(SEL_IS_NF1) * (out(j) - pubv[16 + j]), "nf1", t);
                    z(sv(SEL_IS_OUT0) * (out(j) - pubv[24 + j]), "out0", t);
                    z(sv(SEL_IS_OUT1) * (out(j) - pubv[32 + j]), "out1", t);
                }
                for j in 0..4 {
                    z(sv(SEL_V_LOAD) * (g(V + j, t) - inn(j)), "v load", t);
                    z(sv(SEL_V_ZERO) * g(V + j, t), "v zero", t);
                }
                if t + 1 < n {
                    let t1 = t + 1;
                    let nx = |j: usize| g(in_col(j), t1);
                    let bit1 = g(BIT, t1);
                    for j in 0..8 {
                        z(sv(SEL_CHAIN_RATE) * (nx(j) - out(j)), "chain_rate", t);
                        z(sv(SEL_CHAIN_CAP) * (nx(8 + j) - out(8 + j)), "chain_cap", t);
                        z(sv(SEL_MUX) * ((F::ONE - bit1) * (nx(j) - out(j)) + bit1 * (nx(8 + j) - out(j))), "mux", t);
                        z(sv(SEL_G1_HOLD) * (g(G1 + j, t1) - g(G1 + j, t)), "g1 hold", t);
                        z(sv(SEL_G2_HOLD) * (g(G2 + j, t1) - g(G2 + j, t)), "g2 hold", t);
                    }
                    z(sv(SEL_ACC_RUN) * (g(A_LO, t1) - g(A_LO, t) - g(BIT, t) * sv(SEL_W_LO)), "acc lo", t);
                    z(sv(SEL_ACC_RUN) * (g(A_HI, t1) - g(A_HI, t) - g(BIT, t) * sv(SEL_W_HI)), "acc hi", t);
                    for j in 0..4 {
                        z(sv(SEL_PEEL) * (g(V + j, t) - F::TWO * g(V + j, t1) - g(C + j, t)), "peel", t);
                        z((F::ONE - sv(SEL_ROW_LAST)) * (g(BAL + j, t1) - g(BAL + j, t) - sv(SEL_BAL) * inn(j)), "bal step", t);
                    }
                }
            }
            for t in 0..n { for j in 0..4 { z(s[SEL_ROW_FIRST][t] * g(BAL + j, t), "bal first", t); } }
            let last = s[SEL_ROW_LAST][n - 1];
            assert_eq!(last, F::ONE);
            let k = |a: usize, b: usize| g(C + a, n - 1) + F::TWO * g(C + b, n - 1) - F::TWO;
            let (k0, k1, k2) = (k(0, 1), k(2, 3), k(4, 5));
            let (fee, b) = (limbs(p.fee), |j: usize| g(BAL + j, n - 1));
            let m16 = F::from_u32(65536);
            z(last * (b(0) - fee[0] - m16 * k0), "carry 0", n - 1);
            z(last * (b(1) - fee[1] + k0 - m16 * k1), "carry 1", n - 1);
            z(last * (b(2) - fee[2] + k1 - m16 * k2), "carry 2", n - 1);
            z(last * (b(3) - fee[3] + k2), "carry 3", n - 1);
        }
    }
}

#[test]
fn out_of_range_limb_is_peeled_not_rejected() {
    let (p, w) = random_tx(&mut rng());
    let li = |i: usize| limbs(w.inputs[i].v);
    let lo = |i: usize| limbs(w.outputs[i].v);
    assert_eq!(build_trace_limbs(&p, &w, [li(0), li(1)], [lo(0), lo(1)], 7).values,
               build_trace(&p, &w, 7).values);
    let mut bad = [li(0), li(1)];
    bad[1][2] = F::from_u32(3 * 65536 + 0xabcd);
    let m = build_trace_limbs(&p, &w, bad, [lo(0), lo(1)], 7);
    assert_permutation_rows(&m);
    assert_eq!(cell(&m, 42 + 4, V + 2), bad[1][2]);
    assert_eq!(cell(&m, 42 + 4, in_col(2)), bad[1][2]);
    for t in 0..16 {
        assert_eq!(cell(&m, 42 + 4 + t, C + 2), F::from_u32((0xabcd >> t) & 1));
    }
    assert_eq!(cell(&m, 42 + 20, V + 2), F::from_u32(3));
}

#[test]
fn invalid_witness_does_not_panic() {
    let mut r = rng();
    let junk: [F; 8] = [F::from_u32(9); 8];
    let (p, w) = random_tx(&mut r);
    let mut cases: Vec<(Public, Witness)> = Vec::new();
    let mut c = (p.clone(), w.clone());
    c.1.inputs[0].path[3] = junk;
    cases.push(c);
    let mut c = (p.clone(), w.clone());
    c.1.inputs[1].index ^= 1 << 9;
    cases.push(c);
    let mut c = (p.clone(), w.clone());
    c.1.inputs[0].s = junk;
    cases.push(c);
    let mut c = (p.clone(), w.clone());
    c.0.nf[1] = junk;
    cases.push(c);
    let mut c = (p.clone(), w.clone());
    c.1.inputs[0].v += 1;
    cases.push(c);
    let mut c = (p.clone(), w.clone());
    c.1.outputs[1].v += 1;
    cases.push(c);
    let mut c = (p.clone(), w.clone());
    c.0.nf.swap(0, 1);
    cases.push(c);
    let mut c = (p.clone(), w.clone());
    c.1.inputs[1] = c.1.inputs[0].clone();
    c.0.nf[1] = c.0.nf[0];
    cases.push(c);
    cases.push(tx_with([10, 5], [7, 7], 2, [3, 4], &mut r));
    cases.push(tx_with([5, 0], [u64::MAX, 6], 0, [3, 4], &mut r));
    cases.push(tx_with([0, 0], [u64::MAX, u64::MAX], u64::MAX, [3, 4], &mut r));
    for (p, w) in &cases {
        let m = build_trace(p, w, 7);
        assert_eq!(m.values.len(), 128 * WIDTH);
        assert_permutation_rows(&m);
        assert_ne!(check(p, w), Ok(()));
    }
}
