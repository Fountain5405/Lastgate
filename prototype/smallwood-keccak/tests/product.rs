mod common;
mod d3b;
use common::Rng;
use d3b::tx_cases::{RefCase, cases, edge_cases, fails_instances, fails_rows, forced, honest};
use d3b::{mle256, rk256, shape, ws_of};
use rand::SeedableRng;
use rand::rngs::StdRng;
use smallwood_keccak::product::*;
use smallwood_keccak::tx_layout::*;
use smallwood_keccak::tx_ref::*;
use smallwood_keccak::K256;

fn rows_of(fee: u64, ws: &[bool]) -> Vec<usize> {
    failing_rows(&columns(table(), &b_rows(fee), ws))
}

fn all_cases() -> Vec<RefCase> {
    std::iter::once(honest()).chain(cases()).chain(edge_cases()).collect()
}

#[test]
fn counts_c3() {
    let t = table();
    assert_eq!((t.a[0].len(), t.a[1].len(), t.a[2].len()), (17_216, 16_832, 33_214));
    for (p, list) in t.a.iter().enumerate() {
        assert!(list.windows(2).all(|w| w[0] < w[1]), "sorted by row, no repeated pair");
        assert!(list.iter().all(|&(r, y)| r < 16_578 && y >= 4096), "rows and positions");
        let mut per_row = vec![0usize; 16_578];
        list.iter().for_each(|&(r, _)| per_row[r] += 1);
        assert_eq!(*per_row.iter().max().unwrap(), [9, 3, 3][p], "largest row of list {p}");
    }
    let sh = shape(4);
    let m = tx_affine_maps(&sh);
    let mut read = vec![false; 53_696];
    for &(_, y) in m.a_in.iter().chain(&m.a_out).chain(t.a.iter().flatten()) {
        if (4096..4096 + 53_696).contains(&y) {
            read[y - 4096] = true;
        }
    }
    let unread: Vec<usize> = (0..53_696).filter(|&p| !read[p]).collect();
    assert!(unread.is_empty(), "unread region bits: {:?}", &unread[..unread.len().min(10)]);
    // Every carry bit (c_1..c_64, e_1..e_64) is read by the product table and by no affine map.
    let in_maps = |p: usize| m.a_in.iter().chain(&m.a_out).any(|&(_, y)| y == 4096 + p);
    let in_table = |p: usize| t.a.iter().flatten().any(|&(_, y)| y == 4096 + p);
    for p in 53_568..53_696 {
        assert!(!in_maps(p), "carry bit {p} read by an affine map");
        assert!(in_table(p), "carry bit {p} not read by the table");
    }
}

#[test]
fn kat_rows_hold() {
    let (p, w) = kat_tx();
    let f = fill(&w);
    let ws = ws_of(&f);
    let t = table();
    let b = b_rows(p.fee);
    assert_eq!(failing_rows(&columns(t, &b, &ws)), Vec::<usize>::new());
    let mut flipped = ws.clone();
    let mut check_flip = |y: usize| {
        flipped[y] ^= true;
        assert!(!failing_rows(&columns(t, &b, &flipped)).is_empty(), "flip at {y} undetected");
        flipped[y] ^= true;
    };
    for j in 0..128 {
        check_flip(4096 + 53_568 + j);
    }
    for i in 0..2 {
        for k in 0..32 {
            for x in 0..256 {
                check_flip(4096 + [0, 26_208][i] + 1632 + 768 * k + 512 + x);
            }
        }
    }
}

#[test]
fn majority_identity() {
    for m in 0..8u8 {
        let (a, b, c) = (m & 1 == 1, m & 2 != 0, m & 4 != 0);
        assert_eq!((a & b) | (a & c) | (b & c), a ^ ((a ^ b) & (a ^ c)), "{a} {b} {c}");
    }
}

#[test]
fn edge_amount_rows() {
    for c in edge_cases() {
        let f = forced(c.name);
        let rows = rows_of(c.public.fee, &ws_of(&f));
        assert_eq!(rows, fails_rows(c.name), "{}", c.name);
        assert_eq!(rows.is_empty(), check(&c.public, &c.witness) == Ok(()), "{}", c.name);
        assert_eq!(check(&c.public, &c.witness), c.expected, "{}", c.name);
    }
}

#[test]
fn forced_rows_8_6b() {
    let sh = shape(4);
    let mut n = 0;
    for c in std::iter::once(honest()).chain(cases()).filter(|c| c.name != "equal_markers") {
        let f = forced(c.name);
        let ws = ws_of(&f);
        assert_eq!(rows_of(c.public.fee, &ws), fails_rows(c.name), "{}", c.name);
        // Task 8's part: the instance-level failures of the same filling.
        assert_eq!(smallwood_keccak::tx_layout::instance_failures(&sh, &c.public, &ws), fails_instances(c.name), "{}", c.name);
        n += 1;
    }
    assert_eq!(n, 28);
    assert_eq!(fails_rows("mux_alias_bit").len(), 125);
    assert_eq!(fails_rows("mux_splice").len(), 118);
}

/// Row kinds of 2.7 by row number.
fn row_kind(r: usize) -> usize {
    match r {
        0..=16_383 => 0,
        16_384..=16_447 => 1,
        16_448..=16_511 => 2,
        16_512..=16_575 => 3,
        16_576 => 4,
        _ => 5,
    }
}

/// Table 2.5.2 family of instance k: AK, OK, MK, REC, NODE k < 31, NODE 31, NF, OUT.
fn family(k: usize) -> usize {
    use smallwood_keccak::tx_layout::Kind::*;
    match kind(k) {
        (Ak, ..) => 0,
        (Ok, ..) => 1,
        (Mk, ..) => 2,
        (Rec, ..) => 3,
        (Node, _, lv) => 4 + (lv == 31) as usize,
        (Nf, ..) => 6,
        (Out, ..) => 7,
    }
}

#[test]
fn only_failure_rule_i2() {
    let sh = shape(4);
    let mut fam: Vec<Vec<&str>> = vec![Vec::new(); 8];
    let mut rowk: Vec<Vec<&str>> = vec![Vec::new(); 6];
    for c in all_cases().into_iter().filter(|c| c.name != "equal_markers") {
        let f = forced(c.name);
        let ws = ws_of(&f);
        let inst = smallwood_keccak::tx_layout::instance_failures(&sh, &c.public, &ws);
        let rows = rows_of(c.public.fee, &ws);
        let (fams, kinds): (std::collections::BTreeSet<_>, std::collections::BTreeSet<_>) =
            (inst.iter().map(|&(k, _)| family(k)).collect(), rows.iter().map(|&r| row_kind(r)).collect());
        if rows.is_empty() && fams.len() == 1 {
            fam[*fams.iter().next().unwrap()].push(c.name);
        }
        if inst.is_empty() && kinds.len() == 1 {
            rowk[*kinds.iter().next().unwrap()].push(c.name);
        }
    }
    let want_fam: [&[&str]; 8] = [
        &["unchained_ak"], &["unchained_ok"], &["unchained_mk"], &["unchained_rec"], &["unchained_tree_level6"],
        &["wrong_sk", "wrong_position", "wrong_sk_input1", "wrong_position_input1", "empty_leaf", "not_in_tree", "not_in_tree_input1", "position_alias"],
        &["wrong_nullifier", "wrong_nullifier_input1"], &["output_record_mismatch"],
    ];
    let want_rows: [&[&str]; 6] = [
        &["mux_alias_bit", "mux_splice"], &["lying_input_carry", "lying_input_carry_max"], &["lying_output_carry"],
        &["wraps_u64", "wrap_inputs"], &["wrap_2_65"], &["fee_understated"],
    ];
    for (got, want) in fam.iter().zip(want_fam).chain(rowk.iter().zip(want_rows)) {
        assert!(!got.is_empty());
        for n in want {
            assert!(got.contains(n), "{n} missing from {got:?}");
        }
    }
}

#[test]
fn equal_siblings_free_bit() {
    let sh = shape(4);
    let climb31 = |n: &TxInput| {
        let mut cur = note_record(&n.sk, &n.rnd, &n.nonce, n.v);
        for k in 0..31 {
            let s = n.path[k];
            cur = if n.index >> k & 1 == 0 { h(NODE, &[&cur[..], &s[..]].concat()) } else { h(NODE, &[&s[..], &cur[..]].concat()) };
        }
        cur
    };
    for b in [0u32, 1] {
        let (mut p, mut w) = random_tx(&mut StdRng::seed_from_u64(11), 16);
        let r0 = note_record(&w.inputs[0].sk, &w.inputs[0].rnd, &w.inputs[0].nonce, w.inputs[0].v);
        w.inputs[0].path[0] = r0;
        w.inputs[0].index = w.inputs[0].index & !1 | b;
        let (c0, c1) = (climb31(&w.inputs[0]), climb31(&w.inputs[1]));
        w.inputs[0].path[31] = c1;
        w.inputs[1].path[31] = c0;
        p.tree_root = h(NODE, &[&c0[..], &c1[..]].concat());
        p.nf[0] = nullifier(&w.inputs[0].sk, &r0, w.inputs[0].index);
        assert_eq!(check(&p, &w), Ok(()), "b = {b}");
        let f = fill(&w);
        assert_eq!(f.inputs[0].levels[0][0], f.inputs[0].levels[0][1], "L = R at level 0");
        assert_eq!(f.inputs[0].index & 1, b);
        let ws = ws_of(&f);
        assert!(smallwood_keccak::tx_layout::instance_failures(&sh, &p, &ws).is_empty(), "instances, b = {b}");
        assert!(rows_of(p.fee, &ws).is_empty(), "rows, b = {b}");
    }
}

/// X, Y, Z of spec 2.7 without b, from the values of a filling alone (amounts, carries, index, levels), never from the pair lists
/// or the w* positions, so a wrong, missing or repeated pair in the table shows up.
fn semantic_cols(f: &Filling) -> [Vec<bool>; 3] {
    let mut cols = [vec![false; 1 << 15], vec![false; 1 << 15], vec![false; 1 << 15]];
    let bit = |v: u64, k: usize| k < 64 && v >> k & 1 == 1;
    let lbit = |i: usize, k: usize, part: usize, x: usize| f.inputs[i].levels[k][part][x / 8] >> (x % 8) & 1 == 1;
    // c_k, e_k for k = 1..=64 are bits k - 1 of c, e; c_0 = e_0 = 0.
    let (c, e) = (|k: usize| k > 0 && bit(f.c, k - 1), |k: usize| k > 0 && bit(f.e, k - 1));
    let (a, o) = (|i: usize, k: usize| bit(f.inputs[i].v, k), |j: usize, k: usize| bit(f.outputs[j].v, k));
    // XOR of the committed bits of A_k and B_k.
    let dig_out = |k: usize| if k < 64 { o(0, k) ^ o(1, k) ^ e(k) } else { e(64) };
    let dig_in = |k: usize| if k < 64 { a(0, k) ^ a(1, k) ^ c(k) } else { c(64) };
    let mut set = |r: usize, x: bool, y: bool, z: bool| {
        cols[0][r] = x;
        cols[1][r] = y;
        cols[2][r] = z;
    };
    for i in 0..2 {
        for k in 0..32 {
            for x in 0..256 {
                set(ROW_MUX + 8192 * i + 256 * k + x, lbit(i, k, 2, x), f.inputs[i].index >> k & 1 == 1, lbit(i, k, 0, x) ^ lbit(i, k, 1, x));
            }
        }
    }
    for k in 0..64 {
        set(ROW_CIN + k, a(0, k) ^ c(k + 1), a(0, k) ^ a(1, k), a(0, k) ^ c(k));
        set(ROW_COUT + k, o(0, k) ^ e(k + 1), o(0, k) ^ o(1, k), o(0, k) ^ e(k));
        set(ROW_FREE + k, dig_in(k + 1) ^ dig_out(k + 1) ^ dig_out(k), dig_out(k), dig_in(k));
    }
    set(ROW_TOP, e(64), e(64), c(64));
    set(ROW_BOTTOM, a(0, 0) ^ a(1, 0) ^ o(0, 0) ^ o(1, 0), false, false);
    cols
}

#[test]
fn b_and_pairs_c4() {
    let mut rng = Rng(0xC4);
    let t = table();
    let fees = [0u64, 1, u64::MAX];
    let bs: Vec<_> = fees.iter().map(|&f| b_rows(f)).collect();
    let b_cols: Vec<[Vec<bool>; 3]> = bs.iter().map(|b| std::array::from_fn(|p| {
        let mut col = vec![false; 1 << 15];
        b[p].iter().for_each(|&r| col[r] = true);
        col
    })).collect();
    for b in &bs {
        assert!(b.iter().all(|l| l.len() <= 66 && l.windows(2).all(|w| w[0] < w[1]) && l.iter().all(|&r| (16_512..=16_577).contains(&r))));
    }
    // Three dense random fillings: every bit of every field is random, so no pair can be missing unseen.
    for seed in 0..3u64 {
        let mut f = fill(&random_tx(&mut StdRng::seed_from_u64(seed), 16).1);
        let mut r64 = || rng.u64();
        f.c = r64();
        f.e = r64();
        for n in &mut f.inputs {
            n.v = r64();
            n.index = r64() as u32;
            n.levels.iter_mut().flatten().flatten().for_each(|byte| *byte = r64() as u8);
        }
        f.outputs.iter_mut().for_each(|o| o.v = r64());
        let ws = ws_of(&f);
        let want = semantic_cols(&f);
        let a_w = columns(t, &Default::default(), &ws);
        for _ in 0..20 {
            let r: Vec<K256> = (0..15).map(|_| rk256(&mut rng)).collect();
            for p in 0..3 {
                assert_eq!(pair_tilde(&t.a[p], &r, &ws), mle256(&want[p], &r), "pair_tilde {p}, filling {seed}");
                for (b, cols) in bs.iter().zip(&b_cols) {
                    assert_eq!(b_tilde(&b[p], &r), mle256(&cols[p], &r), "b_tilde {p}");
                }
            }
        }
        assert_eq!(a_w, want, "columns, filling {seed}");
    }
}
