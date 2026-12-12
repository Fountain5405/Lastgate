//! Trace generation: the row program of layout section 4 and the cell rules around it.
use crate::hash::{F, limbs, permute};
use crate::layout::*;
use crate::tx::{Public, Witness};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::GenericPoseidon2LinearLayersKoalaBear as Layers;
use p3_matrix::dense::RowMajorMatrix;

type Extra = [F; WIDTH - P_WIDTH];

pub fn build_trace(p: &Public, w: &Witness, log_height: usize) -> RowMajorMatrix<F> {
    let l = |i: usize| limbs(w.inputs[i].v);
    let o = |i: usize| limbs(w.outputs[i].v);
    build_trace_limbs(p, w, [l(0), l(1)], [o(0), o(1)], log_height)
}

fn signed(x: F) -> i64 {
    let c = x.as_canonical_u32() as i64;
    if c > (F::ORDER_U32 / 2) as i64 { c - F::ORDER_U32 as i64 } else { c }
}

fn cap(tag: u32) -> [F; 8] {
    let mut c = [F::ZERO; 8];
    c[0] = F::from_u32(tag);
    c
}

/// Shifted limbs (V) and peeled bits (C) on the 17 rows from `base`.
fn peel(ex: &mut [Extra], base: usize, lv: [F; 4]) {
    for t in 0..=16 {
        for (j, x) in lv.iter().enumerate() {
            let x = x.as_canonical_u32();
            ex[base + t][V - P_WIDTH + j] = F::from_u32(x >> t);
            if t < 16 { ex[base + t][C - P_WIDTH + j] = F::from_u32((x >> t) & 1); }
        }
    }
}

pub fn build_trace_limbs(p: &Public, w: &Witness, in_limbs: [[F; 4]; 2], out_limbs: [[F; 4]; 2],
                         log_height: usize) -> RowMajorMatrix<F> {
    let n = 1usize << log_height;
    assert!((7..=9).contains(&log_height), "log_height must be 7, 8 or 9");
    let mut ins = vec![[F::ZERO; 16]; n];
    let mut outs = vec![[F::ZERO; 16]; n];
    let mut ex: Vec<Extra> = vec![[F::ZERO; WIDTH - P_WIDTH]; n];
    macro_rules! put {
        ($r:expr, $rate:expr, $cap:expr) => {{
            let (r, rate, capacity): (usize, [F; 8], [F; 8]) = ($r, $rate, $cap);
            ins[r][..8].copy_from_slice(&rate);
            ins[r][8..].copy_from_slice(&capacity);
            outs[r] = permute(ins[r]);
        }};
    }
    let head = |o: &[F; 16]| -> [F; 8] { o[..8].try_into().unwrap() };
    let tail = |o: &[F; 16]| -> [F; 8] { o[8..].try_into().unwrap() };
    let amount = |lv: [F; 4], rho: &[F; 8]| -> [F; 8] {
        [lv[0], lv[1], lv[2], lv[3], rho[0], rho[1], rho[2], rho[3]]
    };
    let rho_tail = |rho: &[F; 8]| -> [F; 8] {
        [rho[4], rho[5], rho[6], rho[7], F::ZERO, F::ZERO, F::ZERO, F::ZERO]
    };
    for i in 0..2 {
        let (b, nt, lv) = (INPUT_ROWS * i, &w.inputs[i], in_limbs[i]);
        put!(b, nt.s, cap(1));
        put!(b + 1, head(&outs[b]), cap(3));
        put!(b + 2, nt.r, tail(&outs[b + 1]));
        put!(b + 3, head(&outs[b + 2]), cap(4));
        put!(b + 4, amount(lv, &nt.rho), tail(&outs[b + 3]));
        put!(b + 5, rho_tail(&nt.rho), tail(&outs[b + 4]));
        let rec = head(&outs[b + 5]);
        let mut cur = rec;
        let (mut lo, mut hi) = (0u32, 0u32);
        for k in 0..32 {
            let bit = (nt.index >> k) & 1;
            let sib = nt.path[k];
            let (l, r) = if bit == 0 { (cur, sib) } else { (sib, cur) };
            put!(b + 6 + k, l, r);
            cur = head(&outs[b + 6 + k]);
            ex[b + 6 + k][BIT - P_WIDTH] = F::from_u32(bit);
        }
        put!(b + 38, nt.s, cap(2));
        put!(b + 39, head(&outs[b + 38]), cap(5));
        put!(b + 40, rec, tail(&outs[b + 39]));
        let (idx_lo, idx_hi) = (nt.index & 0xffff, nt.index >> 16);
        let mut idx = [F::ZERO; 8];
        idx[0] = F::from_u32(idx_lo);
        idx[1] = F::from_u32(idx_hi);
        put!(b + 41, idx, tail(&outs[b + 40]));
        for t in 0..=41 {
            let e = &mut ex[b + t];
            if t <= 38 { e[G1 - P_WIDTH..G1 - P_WIDTH + 8].copy_from_slice(&nt.s); }
            if (5..=40).contains(&t) { e[G2 - P_WIDTH..G2 - P_WIDTH + 8].copy_from_slice(&rec); }
            e[A_LO - P_WIDTH] = F::from_u32(lo);
            e[A_HI - P_WIDTH] = F::from_u32(hi);
            if (6..=37).contains(&t) && (nt.index >> (t - 6)) & 1 == 1 {
                if t - 6 < 16 { lo += 1 << (t - 6) } else { hi += 1 << (t - 22) }
            }
        }
        peel(&mut ex, b + 4, lv);
    }
    for i in 0..2 {
        let (b, o, lv) = (OUTPUT_BASE + OUTPUT_ROWS * i, &w.outputs[i], out_limbs[i]);
        put!(b, o.ok, cap(4));
        put!(b + 1, amount(lv, &o.rho), tail(&outs[b]));
        put!(b + 2, rho_tail(&o.rho), tail(&outs[b + 1]));
        peel(&mut ex, b + 1, lv);
    }
    let sel = &selectors(log_height)[SEL_BAL];
    for r in 0..n - 1 {
        for j in 0..4 {
            ex[r + 1][BAL - P_WIDTH + j] = ex[r][BAL - P_WIDTH + j] + sel[r] * ins[r][j];
        }
    }
    let fee = limbs(p.fee);
    let mut prev = 0i64;
    for j in 0..3 {
        let left = signed(ex[n - 1][BAL - P_WIDTH + j]) - fee[j].as_canonical_u32() as i64 + prev;
        let k = left.div_euclid(65536).clamp(-2, 1);
        ex[n - 1][C - P_WIDTH + 2 * j] = F::from_u32(((k + 2) & 1) as u32);
        ex[n - 1][C - P_WIDTH + 2 * j + 1] = F::from_u32(((k + 2) >> 1) as u32);
        prev = k;
    }
    let pt = p3_poseidon2_air::generate_trace_rows::<F, Layers, 16, 3, 0, 4, 20>(ins, &p2_constants(), 0);
    let mut values = Vec::with_capacity(n * WIDTH);
    for (prow, erow) in pt.values.chunks(P_WIDTH).zip(&ex) {
        values.extend_from_slice(prow);
        values.extend_from_slice(erow);
    }
    RowMajorMatrix::new(values, WIDTH)
}
