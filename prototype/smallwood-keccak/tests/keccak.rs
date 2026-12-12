mod common;
use common::{Rng, pad2048};
use smallwood_keccak::field::*;
use smallwood_keccak::keccak::*;

// Copied by hand from keccak-0.1.6 src/lib.rs L82-107.
const RC_CRATE: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

// keccak-0.1.6 src/lib.rs L11-21 and L24-32.
const ZERO1: State = [
    0xF1258F7940E1DDE7, 0x84D5CCF933C0478A, 0xD598261EA65AA9EE, 0xBD1547306F80494D,
    0x8B284E056253D057, 0xFF97A42D7F8E6FD4, 0x90FEE5A0A44647C4, 0x8C5BDA0CD6192E76,
    0xAD30A6F71B19059C, 0x30935AB7D08FFC64, 0xEB5AA93F2317D635, 0xA9A6E6260D712103,
    0x81A57C16DBCF555F, 0x43B831CD0347C826, 0x01F22F1A11A5569F, 0x05E5635A21D9AE61,
    0x64BEFEF28CC970F2, 0x613670957BC46611, 0xB87C5A554FD00ECB, 0x8C3EE88A1CCF32C8,
    0x940C7922AE3A2614, 0x1841F924A2C509E4, 0x16F53526E70465C2, 0x75F644E97F30A13B,
    0xEAF1FF7B5CECA249,
];
const ZERO2: State = [
    0x2D5C954DF96ECB3C, 0x6A332CD07057B56D, 0x093D8D1270D76B6C, 0x8A20D9B25569D094,
    0x4F9C4F99E5E7F156, 0xF957B9A2DA65FB38, 0x85773DAE1275AF0D, 0xFAF4F247C3D810F7,
    0x1F1B9EE6F79A8759, 0xE4FECC0FEE98B425, 0x68CE61B6B9CE68A1, 0xDEEA66C4BA8F974F,
    0x33C43D836EAFB1F5, 0xE00654042719DBD9, 0x7CF8A9F009831265, 0xFD5449A6BF174743,
    0x97DDAD33D8994B40, 0x48EAD5FC5D0BE774, 0xE3B8C8EE55B7B03C, 0x91A0226E649E42E9,
    0x900E3129E7BADD7B, 0x202A9EC5FAA3CCE8, 0x5B3402464E1C3DB6, 0x609F4E62A44C1059,
    0x20D06CD26A8FBF5C,
];

#[test]
fn rho_by_algorithm() {
    let r = rho_offsets();
    assert_eq!(r[0][0], 0);
    assert_eq!(r[1][0], 1);
    let mut all: Vec<u32> = r.iter().flatten().copied().collect();
    all.sort();
    all.dedup();
    assert_eq!(all.len(), 25);
}

#[test]
fn rc_matches_crate_table() {
    let rc = round_constants();
    assert_eq!(rc, RC_CRATE);
    assert_eq!(rc[0], 0x0000000000000001);
    assert_eq!(rc[23], 0x8000000080008008);
}

#[test]
fn f1600_zero_c2() {
    let mut a = [0u64; 25];
    f1600(&mut a);
    assert_eq!(a, ZERO1);
    f1600(&mut a);
    assert_eq!(a, ZERO2);
    assert_eq!(z0()[0], [0u64; 25]);
    assert_eq!(z0()[24], ZERO1);
}

#[test]
fn matches_crate() {
    let mut g = Rng(1);
    for _ in 0..1000 {
        let s = g.state();
        let (mut a, mut b) = (s, s);
        f1600(&mut a);
        keccak::f1600(&mut b);
        assert_eq!(a, b);
    }
    for r in 1..=24 {
        for _ in 0..20 {
            let s = g.state();
            let (mut a, mut b) = (s, s);
            for i in 24 - r..24 {
                round(&mut a, i);
            }
            keccak::p1600(&mut b, r);
            assert_eq!(a, b, "r = {r}");
        }
    }
}

#[test]
fn matrices_c3() {
    let m = matrices();
    for s in [&m.off, &m.left, &m.right] {
        assert_eq!(s.rows.len(), 2048);
        let mut ones = 0;
        for (j, row) in s.rows.iter().enumerate() {
            if j < 1600 {
                assert_eq!(row.len(), 11);
            } else {
                assert!(row.is_empty());
            }
            assert!(row.windows(2).all(|w| w[0] < w[1]));
            assert!(row.iter().all(|&c| c < 1600));
            ones += row.len();
        }
        assert_eq!(ones, 17_600);
    }
    for j in 0..1600 {
        assert_eq!(m.left.rows[j], m.off.rows[sh(1, j)]);
        assert_eq!(m.right.rows[j], m.off.rows[sh(2, j)]);
    }
}

#[test]
fn decomposed_round_c3() {
    let mut g = Rng(2);
    for i in 0..1000 {
        let s = g.state();
        let i_r = i % 24;
        let mut n = s;
        round(&mut n, i_r);
        assert_eq!(
            round_decomposed(&pad2048(to_bits(&s)), i_r),
            pad2048(to_bits(&n))
        );
    }
}

#[test]
fn a_tilde_brute() {
    let mut g = Rng(3);
    let m = matrices();
    for _ in 0..20 {
        let rx: Vec<K> = (0..11).map(|_| g.k()).collect();
        let ry: Vec<K> = (0..11).map(|_| g.k()).collect();
        let tabs = a_tilde_tables(&rx);
        for (t, s) in tabs.iter().zip([&m.off, &m.left, &m.right]) {
            let mut sum = K::ZERO;
            for y in 0..2048 {
                sum = sum + t[y] * eq_eval(&ry, &(0..11).map(|i| if y >> i & 1 == 1 { K::ONE } else { K::ZERO }).collect::<Vec<_>>());
            }
            let mut brute = K::ZERO;
            for (x, row) in s.rows.iter().enumerate() {
                for &y in row {
                    let bx: Vec<K> = (0..11).map(|i| if x >> i & 1 == 1 { K::ONE } else { K::ZERO }).collect();
                    let by: Vec<K> = (0..11).map(|i| if y >> i & 1 == 1 { K::ONE } else { K::ZERO }).collect();
                    brute = brute + eq_eval(&rx, &bx) * eq_eval(&ry, &by);
                }
            }
            assert_eq!(sum, a_tilde_eval(s, &rx, &ry));
            assert_eq!(sum, brute);
        }
    }
}
