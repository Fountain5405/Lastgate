//! Column positions, selector table and Poseidon2 AIR parameters; layout file, sections 3 to 5.
use crate::hash::F;
use core::borrow::Borrow;
use p3_field::PrimeCharacteristicRing;
use p3_koala_bear::{
    GenericPoseidon2LinearLayersKoalaBear, KOALABEAR_POSEIDON2_RC_16_EXTERNAL_FINAL,
    KOALABEAR_POSEIDON2_RC_16_EXTERNAL_INITIAL, KOALABEAR_POSEIDON2_RC_16_INTERNAL,
};
use p3_poseidon2_air::{Poseidon2Cols, RoundConstants};
use std::sync::OnceLock;

pub const P_WIDTH: usize = 164;
pub const WIDTH: usize = 197;
pub const USED_ROWS: usize = 120;
pub const G1: usize = 164;
pub const G2: usize = 172;
pub const A_LO: usize = 180;
pub const A_HI: usize = 181;
pub const BIT: usize = 182;
pub const V: usize = 183;
pub const C: usize = 187;
pub const BAL: usize = 193;
pub const INPUT_ROWS: usize = 42;
pub const OUTPUT_ROWS: usize = 18;
pub const OUTPUT_BASE: usize = 84;

pub const NUM_SELECTORS: usize = 29;
pub const SEL_START: usize = 0;
pub const SEL_TAGVAL: usize = 1;
pub const SEL_CHAIN_RATE: usize = 2;
pub const SEL_CHAIN_CAP: usize = 3;
pub const SEL_MUX: usize = 4;
pub const SEL_ZERO_HI: usize = 5;
pub const SEL_ZERO_FROM2: usize = 6;
pub const SEL_G1_LOAD: usize = 7;
pub const SEL_G1_HOLD: usize = 8;
pub const SEL_G1_USE: usize = 9;
pub const SEL_G2_LOAD: usize = 10;
pub const SEL_G2_HOLD: usize = 11;
pub const SEL_G2_USE: usize = 12;
pub const SEL_SEC_FIRST: usize = 13;
pub const SEL_ACC_RUN: usize = 14;
pub const SEL_W_LO: usize = 15;
pub const SEL_W_HI: usize = 16;
pub const SEL_IDX_USE: usize = 17;
pub const SEL_V_LOAD: usize = 18;
pub const SEL_PEEL: usize = 19;
pub const SEL_V_ZERO: usize = 20;
pub const SEL_BAL: usize = 21;
pub const SEL_IS_ROOT: usize = 22;
pub const SEL_IS_NF0: usize = 23;
pub const SEL_IS_NF1: usize = 24;
pub const SEL_IS_OUT0: usize = 25;
pub const SEL_IS_OUT1: usize = 26;
pub const SEL_ROW_FIRST: usize = 27;
pub const SEL_ROW_LAST: usize = 28;

pub type P2Air = p3_poseidon2_air::Poseidon2Air<F, GenericPoseidon2LinearLayersKoalaBear, 16, 3, 0, 4, 20>;
type Cols<T> = Poseidon2Cols<T, 16, 3, 0, 4, 20>;

pub fn p2_constants() -> RoundConstants<F, 16, 4, 20> {
    RoundConstants::new(
        KOALABEAR_POSEIDON2_RC_16_EXTERNAL_INITIAL,
        KOALABEAR_POSEIDON2_RC_16_INTERNAL,
        KOALABEAR_POSEIDON2_RC_16_EXTERNAL_FINAL,
    )
}

/// Column of each permutation cell, read off the library's own column struct.
fn cols() -> &'static ([usize; 16], [usize; 16]) {
    static CELLS: OnceLock<([usize; 16], [usize; 16])> = OnceLock::new();
    CELLS.get_or_init(|| {
        let idx: Vec<usize> = (0..P_WIDTH).collect();
        let c: &Cols<usize> = idx.as_slice().borrow();
        (c.inputs, c.ending_full_rounds[3].post)
    })
}

pub fn in_col(j: usize) -> usize { cols().0[j] }
pub fn out_col(j: usize) -> usize { cols().1[j] }

pub fn selectors(log_height: usize) -> Vec<Vec<F>> {
    assert!((7..=9).contains(&log_height), "log_height must be 7, 8 or 9");
    let n = 1usize << log_height;
    let mut s = vec![vec![F::ZERO; n]; NUM_SELECTORS];
    let one = F::ONE;
    s[SEL_ROW_FIRST][0] = one;
    s[SEL_ROW_LAST][n - 1] = one;
    for i in 0..2 {
        let b = INPUT_ROWS * i;
        for (sel, offs) in [
            (SEL_START, vec![0, 1, 3, 38, 39]),
            (SEL_CHAIN_RATE, vec![0, 2, 38]),
            (SEL_CHAIN_CAP, vec![1, 3, 4, 39, 40]),
            (SEL_MUX, (5..=36).collect()),
            (SEL_ZERO_HI, vec![5]),
            (SEL_ZERO_FROM2, vec![41]),
            (SEL_G1_LOAD, vec![0]),
            (SEL_G1_HOLD, (0..=37).collect()),
            (SEL_G1_USE, vec![38]),
            (SEL_G2_LOAD, vec![5]),
            (SEL_G2_HOLD, (5..=39).collect()),
            (SEL_G2_USE, vec![40]),
            (SEL_SEC_FIRST, vec![0]),
            (SEL_ACC_RUN, (0..=40).collect()),
            (SEL_IDX_USE, vec![41]),
            (SEL_V_LOAD, vec![4]),
            (SEL_PEEL, (4..=19).collect()),
            (SEL_V_ZERO, vec![20]),
            (SEL_IS_ROOT, vec![37]),
            (SEL_IS_NF0 + i, vec![41]),
        ] {
            for o in offs { s[sel][b + o] = one; }
        }
        for (o, t) in [(0, 1u32), (1, 3), (3, 4), (38, 2), (39, 5)] {
            s[SEL_TAGVAL][b + o] = F::from_u32(t);
        }
        for k in 0..16 {
            s[SEL_W_LO][b + 6 + k] = F::from_u32(1 << k);
            s[SEL_W_HI][b + 22 + k] = F::from_u32(1 << k);
        }
        s[SEL_BAL][b + 4] = one;
    }
    for i in 0..2 {
        let b = OUTPUT_BASE + OUTPUT_ROWS * i;
        for (sel, offs) in [
            (SEL_START, vec![0]),
            (SEL_CHAIN_CAP, vec![0, 1]),
            (SEL_ZERO_HI, vec![2]),
            (SEL_V_LOAD, vec![1]),
            (SEL_PEEL, (1..=16).collect()),
            (SEL_V_ZERO, vec![17]),
            (SEL_IS_OUT0 + i, vec![2]),
        ] {
            for o in offs { s[sel][b + o] = one; }
        }
        s[SEL_TAGVAL][b] = F::from_u32(4);
        s[SEL_BAL][b + 1] = -one;
    }
    s
}
