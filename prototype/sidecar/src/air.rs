//! The constraint table: layout file, section 6.
use crate::hash::F;
use crate::layout::*;
use crate::tx::Public;
use p3_air::{Air, AirBuilder, BaseAir, WindowAccess, check_all_constraints};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::SubAirBuilder;
use std::borrow::Cow;

pub struct SidecarAir {
    log_height: usize,
    p2: P2Air,
    sel: Vec<Vec<F>>,
}

impl SidecarAir {
    pub fn new(log_height: usize) -> Self {
        Self { log_height, p2: P2Air::new(p2_constants()), sel: selectors(log_height) }
    }
    pub fn log_height(&self) -> usize { self.log_height }
}

impl BaseAir<F> for SidecarAir {
    fn width(&self) -> usize { WIDTH }
    fn num_public_values(&self) -> usize { 52 }
    fn num_periodic_columns(&self) -> usize { NUM_SELECTORS }
    fn periodic_columns(&self) -> Cow<'_, [Vec<F>]> { Cow::Borrowed(&self.sel) }
    fn max_constraint_degree(&self) -> Option<usize> { Some(3) }
}

impl<AB: AirBuilder<F = F>> Air<AB> for SidecarAir {
    fn eval(&self, builder: &mut AB) {
        // 1. Permutation
        let mut sub = SubAirBuilder::<AB, P2Air, AB::Var>::new(builder, 0..P_WIDTH);
        self.p2.eval(&mut sub);

        let main = builder.main();
        let (cur_row, nxt_row) = (main.current_slice(), main.next_slice());
        let cur = |c: usize| -> AB::Expr { cur_row[c].into() };
        let nxt = |c: usize| -> AB::Expr { nxt_row[c].into() };
        let (inn, out) = (|j: usize| cur(in_col(j)), |j: usize| cur(out_col(j)));
        let inn1 = |j: usize| nxt(in_col(j));
        let s: Vec<AB::Expr> = builder.periodic_values().iter().map(|&x| x.into()).collect();
        let pv: Vec<AB::Expr> = builder.public_values().iter().map(|&x| x.into()).collect();
        let (one, two) = (AB::Expr::ONE, AB::Expr::TWO);
        let bit1 = nxt(BIT);

        // 2. Sponge start
        builder.assert_zero(s[SEL_START].clone() * inn(8) - s[SEL_TAGVAL].clone());
        for j in 0..7 { builder.assert_zero(s[SEL_START].clone() * inn(9 + j)); }
        for j in 0..8 {
            // 3. Rate chained
            builder.assert_zero(s[SEL_CHAIN_RATE].clone() * (inn1(j) - out(j)));
            // 4. Capacity chained
            builder.assert_zero(s[SEL_CHAIN_CAP].clone() * (inn1(8 + j) - out(8 + j)));
            // 5. Tree step
            let left = (one.clone() - bit1.clone()) * (inn1(j) - out(j));
            let right = bit1.clone() * (inn1(8 + j) - out(j));
            builder.assert_zero(s[SEL_MUX].clone() * (left + right));
        }
        // 6. Booleans
        builder.assert_zero(cur(BIT) * (cur(BIT) - one.clone()));
        for j in 0..6 { builder.assert_zero(cur(C + j) * (cur(C + j) - one.clone())); }
        // 7. Fixed zeros
        for j in 0..4 { builder.assert_zero(s[SEL_ZERO_HI].clone() * inn(4 + j)); }
        for j in 0..6 { builder.assert_zero(s[SEL_ZERO_FROM2].clone() * inn(2 + j)); }
        for j in 0..8 {
            // 8. Secret register
            builder.assert_zero(s[SEL_G1_LOAD].clone() * (cur(G1 + j) - inn(j)));
            builder.assert_zero(s[SEL_G1_HOLD].clone() * (nxt(G1 + j) - cur(G1 + j)));
            builder.assert_zero(s[SEL_G1_USE].clone() * (inn(j) - cur(G1 + j)));
            // 9. Record register
            builder.assert_zero(s[SEL_G2_LOAD].clone() * (cur(G2 + j) - out(j)));
            builder.assert_zero(s[SEL_G2_HOLD].clone() * (nxt(G2 + j) - cur(G2 + j)));
            builder.assert_zero(s[SEL_G2_USE].clone() * (inn(j) - cur(G2 + j)));
        }
        // 10. Index
        builder.assert_zero(s[SEL_SEC_FIRST].clone() * cur(A_LO));
        builder.assert_zero(s[SEL_SEC_FIRST].clone() * cur(A_HI));
        let step_lo = nxt(A_LO) - cur(A_LO) - cur(BIT) * s[SEL_W_LO].clone();
        let step_hi = nxt(A_HI) - cur(A_HI) - cur(BIT) * s[SEL_W_HI].clone();
        builder.assert_zero(s[SEL_ACC_RUN].clone() * step_lo);
        builder.assert_zero(s[SEL_ACC_RUN].clone() * step_hi);
        builder.assert_zero(s[SEL_IDX_USE].clone() * (inn(0) - cur(A_LO)));
        builder.assert_zero(s[SEL_IDX_USE].clone() * (inn(1) - cur(A_HI)));
        // 11. Limb range
        for j in 0..4 {
            builder.assert_zero(s[SEL_V_LOAD].clone() * (cur(V + j) - inn(j)));
            let peel = cur(V + j) - two.clone() * nxt(V + j) - cur(C + j);
            builder.assert_zero(s[SEL_PEEL].clone() * peel);
            builder.assert_zero(s[SEL_V_ZERO].clone() * cur(V + j));
        }
        // 12. Balance. Only the table's own row selectors are used: they repeat with the row
        // program, so a taller table must balance in every repetition (layout section 9).
        for j in 0..4 {
            builder.assert_zero(s[SEL_ROW_FIRST].clone() * cur(BAL + j));
            let step = nxt(BAL + j) - cur(BAL + j) - s[SEL_BAL].clone() * inn(j);
            builder.assert_zero((one.clone() - s[SEL_ROW_LAST].clone()) * step);
        }
        let k = |a: usize| cur(C + a) + two.clone() * cur(C + a + 1) - two.clone();
        let (k0, k1, k2) = (k(0), k(2), k(4));
        let m16 = AB::Expr::from_u32(65536);
        let fee = |j: usize| pv[40 + j].clone();
        let last = &s[SEL_ROW_LAST];
        builder.assert_zero(last.clone() * (cur(BAL) - fee(0) - m16.clone() * k0.clone()));
        builder.assert_zero(last.clone() * (cur(BAL + 1) - fee(1) + k0 - m16.clone() * k1.clone()));
        builder.assert_zero(last.clone() * (cur(BAL + 2) - fee(2) + k1 - m16 * k2.clone()));
        builder.assert_zero(last.clone() * (cur(BAL + 3) - fee(3) + k2));
        // 13. Public values
        for j in 0..8 {
            let lines = [
                (SEL_IS_ROOT, 0),
                (SEL_IS_NF0, 8),
                (SEL_IS_NF1, 16),
                (SEL_IS_OUT0, 24),
                (SEL_IS_OUT1, 32),
            ];
            for (sel, base) in lines {
                builder.assert_zero(s[sel].clone() * (out(j) - pv[base + j].clone()));
            }
        }
    }
}

/// True when every constraint holds on every row. A trace whose height is not `1 << log_height`
/// is not satisfying: the selector columns repeat on a taller trace (layout section 9).
pub fn satisfied(p: &Public, trace: &RowMajorMatrix<F>, log_height: usize) -> bool {
    trace.height() == 1 << log_height
        && check_all_constraints(&SidecarAir::new(log_height), trace, &p.to_values(), Some(1)).is_ok()
}

/// Every violated constraint as (row, constraint index); the index is the position of the
/// failing `assert_zero` in evaluation order (the permutation's constraints come first). A trace
/// whose height is not `1 << log_height` gives the single marker `(usize::MAX, usize::MAX)`.
pub fn failures(p: &Public, trace: &RowMajorMatrix<F>, log_height: usize) -> Vec<(usize, usize)> {
    if trace.height() != 1 << log_height { return vec![(usize::MAX, usize::MAX)]; }
    check_all_constraints(&SidecarAir::new(log_height), trace, &p.to_values(), None)
        .failures
        .iter()
        .map(|x| (x.row, x.constraint))
        .collect()
}
