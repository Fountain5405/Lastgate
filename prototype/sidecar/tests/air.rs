use p3_air::check_all_constraints;
use p3_field::PrimeCharacteristicRing;
use p3_koala_bear::GenericPoseidon2LinearLayersKoalaBear as Layers;
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::{AirLayout, get_max_constraint_degree};
use rand::SeedableRng;
use rand::rngs::StdRng;
use sidecar::air::{SidecarAir, failures, satisfied};
use sidecar::hash::{Digest, F, hs, limbs};
use sidecar::layout::*;
use sidecar::testgen::{random_tx, tx_with};
use sidecar::trace::{build_trace, build_trace_limbs};
use sidecar::tree::SparseTree;
use sidecar::tx::*;

const LH: usize = 7;

fn rng() -> StdRng { StdRng::seed_from_u64(21) }

fn f(x: u32) -> F { F::from_u32(x) }

fn base() -> (Public, Witness, RowMajorMatrix<F>) {
    let (p, w) = random_tx(&mut rng());
    let m = build_trace(&p, &w, LH);
    assert!(satisfied(&p, &m, LH), "the unmutated trace must satisfy");
    (p, w, m)
}

fn cell(m: &mut RowMajorMatrix<F>, r: usize, c: usize) -> &mut F { &mut m.values[r * WIDTH + c] }

/// Rewrite the 164 permutation cells of row `r` from its (changed) input cells.
fn recompute(m: &mut RowMajorMatrix<F>, r: usize) {
    let inp: [F; 16] = core::array::from_fn(|j| m.values[r * WIDTH + in_col(j)]);
    let t = p3_poseidon2_air::generate_trace_rows::<F, Layers, 16, 3, 0, 4, 20>(vec![inp], &p2_constants(), 0);
    m.values[r * WIDTH..r * WIDTH + P_WIDTH].copy_from_slice(&t.values);
}

fn failing_rows(p: &Public, m: &RowMajorMatrix<F>) -> Vec<usize> {
    let rep = check_all_constraints(&SidecarAir::new(LH), m, &p.to_values(), None);
    let mut rows: Vec<usize> = rep.failures.iter().map(|x| x.row).collect();
    rows.dedup();
    rows
}

#[test]
fn valid_instances_satisfy() {
    let mut r = rng();
    for _ in 0..2000 {
        let (p, w) = random_tx(&mut r);
        assert!(satisfied(&p, &build_trace(&p, &w, 7), 7));
    }
    for lh in [8, 9] {
        for _ in 0..20 {
            let (p, w) = random_tx(&mut r);
            assert!(satisfied(&p, &build_trace(&p, &w, lh), lh), "log_height {lh}");
        }
    }
}

#[test]
fn boundaries_satisfy() {
    let (p, w) = tx_with([0, u64::MAX], [u64::MAX, 0], 0, [0, u32::MAX], &mut StdRng::seed_from_u64(7));
    assert_eq!(check(&p, &w), Ok(()));
    assert!(satisfied(&p, &build_trace(&p, &w, LH), LH));
}

#[test]
fn carries_with_borrow_satisfy() {
    let mut r = rng();
    for (i, o, fee) in [
        ([0x0001_0000_0000_0000u64, 1], [0x0000_ffff_ffff_ffffu64, 1], 1u64),
        ([0xffff, 0xffff], [0x1_fffd, 0], 1),
    ] {
        let (p, w) = tx_with(i, o, fee, [3, 4], &mut r);
        assert_eq!(check(&p, &w), Ok(()));
        assert!(satisfied(&p, &build_trace(&p, &w, LH), LH), "{i:x?}");
    }
}

type Mutation = (&'static str, fn(&mut StdRng) -> (Public, Witness));

fn digest(r: &mut StdRng) -> Digest {
    use rand::Rng;
    core::array::from_fn(|_| f(r.next_u32() % 1_000_000))
}

#[test]
fn reference_and_table_agree_on_mutations() {
    let table: [Mutation; 11] = [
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
        ("same_leaf_twice", |r| {
            let (mut p, mut w) = random_tx(r);
            w.inputs[1] = w.inputs[0].clone();
            p.nf[1] = p.nf[0];
            (p, w)
        }),
    ];
    for (name, make) in table {
        for seed in 0..20 {
            let (p, w) = make(&mut StdRng::seed_from_u64(seed));
            assert_ne!(check(&p, &w), Ok(()), "{name} {seed}");
            // same_leaf_twice doubles input 0's amount, so the balance lines reject it here
            assert!(!satisfied(&p, &build_trace(&p, &w, LH), LH), "{name} {seed}");
        }
    }
}

#[test]
fn same_leaf_twice_with_equal_amounts_is_accepted_by_the_table() {
    // the marker check is outside the proof; with balanced amounts nothing in the table objects
    for seed in 0..20 {
        let (mut p, mut w) = tx_with([9, 9], [9, 9], 0, [3, 4], &mut StdRng::seed_from_u64(seed));
        w.inputs[1] = w.inputs[0].clone();
        p.nf[1] = p.nf[0];
        assert_eq!(check(&p, &w), Err(Violation::EqualMarkers), "{seed}");
        assert!(satisfied(&p, &build_trace(&p, &w, LH), LH), "{seed}");
    }
}

/// One cell changed on a valid trace; `rec` rewrites that row's permutation cells too.
fn live(name: &str, row: usize, col: usize, to: F, rec: bool) {
    let (p, _, mut m) = base();
    *cell(&mut m, row, col) = to;
    if rec { recompute(&mut m, row); }
    assert!(!satisfied(&p, &m, LH), "{name}");
}

#[test]
fn each_constraint_group_is_live() {
    let (_, _, b) = base();
    let old = |r: usize, c: usize| b.values[r * WIDTH + c];
    let bump = |r: usize, c: usize| old(r, c) + F::ONE;
    // group 1
    live("g1 interior cell", 3, 40, bump(3, 40), false);
    // group 2
    live("g2 tag", 0, in_col(8), f(2), true);
    live("g2 capacity zero", 3, in_col(12), f(1), true);
    // group 3
    live("g3", 1, in_col(0), bump(1, in_col(0)), true);
    // group 4
    live("g4", 2, in_col(9), bump(2, in_col(9)), true);
    // group 5
    live("g5", 9, BIT, F::ONE - old(9, BIT), false);
    // group 6
    live("g6 C", 125, C, f(2), false);
    live("g6 BIT", 125, BIT, f(2), false);
    // group 7
    live("g7 zero_hi", 5, in_col(5), f(1), true);
    live("g7 zero_from2", 41, in_col(3), f(1), true);
    // groups 8 to 11
    live("g8", 20, G1, bump(20, G1), false);
    live("g9", 20, G2, bump(20, G2), false);
    live("g10", 10, A_LO, bump(10, A_LO), false);
    live("g11 peel", 9, V + 2, bump(9, V + 2), false);
    // group 12
    live("g12 balance", 60, BAL + 1, bump(60, BAL + 1), false);
    live("g12 balance first row", 0, BAL, F::ONE, false);
    for j in 0..6 { live(&format!("g12 last-row C[{j}]"), 127, C + j, F::ONE - old(127, C + j), false); }
    // group 13
    let (p, _, m) = base();
    for j in [0, 7] {
        let mut q = p.clone();
        q.root[j] += F::ONE;
        assert!(!satisfied(&q, &m, LH), "root {j}");
        for i in 0..2 {
            let mut q = p.clone();
            q.nf[i][j] += F::ONE;
            assert!(!satisfied(&q, &m, LH), "nf {i} {j}");
            let mut q = p.clone();
            q.out_rec[i][j] += F::ONE;
            assert!(!satisfied(&q, &m, LH), "out_rec {i} {j}");
        }
    }
}

/// The record of `layout` section 1 over raw (possibly out-of-range) limbs.
fn raw_rec(ok: &Digest, lv: [F; 4], rho: &Digest) -> Digest {
    let mut m = Vec::new();
    m.extend_from_slice(ok);
    m.extend_from_slice(&lv);
    m.extend_from_slice(&rho[..4]);
    m.extend_from_slice(&rho[4..]);
    m.extend_from_slice(&[F::ZERO; 4]);
    hs(4, &m)
}

fn limb_of_65536_in(input: usize) -> (Public, RowMajorMatrix<F>) {
    let mut r = rng();
    // input `input` holds the amount 65536 as limbs [65536, 0, 0, 0]; the sum stays balanced
    let mut amounts = [7u64, 9];
    amounts[input] = 65536;
    let total = amounts[0] + amounts[1];
    let (mut p, mut w) = tx_with(amounts, [total, 0], 0, [3, 4], &mut r);
    let n = &w.inputs[input];
    let bad = raw_rec(&ok(&ak(&n.s), &n.r), [f(65536), F::ZERO, F::ZERO, F::ZERO], &n.rho);
    let other = input_rec(&w.inputs[1 - input]);
    let mut t = SparseTree::new();
    t.insert(w.inputs[input].index, bad);
    t.insert(w.inputs[1 - input].index, other);
    for n in w.inputs.iter_mut() { n.path = t.path(n.index); }
    p.root = t.root();
    p.nf[input] = nf(&mk(&w.inputs[input].s), &bad, w.inputs[input].index);
    p.nf[1 - input] = nf(&mk(&w.inputs[1 - input].s), &other, w.inputs[1 - input].index);
    let mut il = [limbs(amounts[0]), limbs(amounts[1])];
    il[input] = [f(65536), F::ZERO, F::ZERO, F::ZERO];
    let ol = [limbs(w.outputs[0].v), limbs(w.outputs[1].v)];
    let m = build_trace_limbs(&p, &w, il, ol, LH);
    (p, m)
}

#[test]
fn limb_of_65536_is_rejected_on_an_input() {
    for input in 0..2 {
        let (p, m) = limb_of_65536_in(input);
        assert!(!satisfied(&p, &m, LH), "input {input}");
        // every hash, register, index and balance line holds: only the limb range fails
        assert_eq!(failing_rows(&p, &m), vec![42 * input + 20], "input {input}");
    }
}

#[test]
fn limb_of_65536_is_rejected_on_an_output() {
    for output in 0..2 {
        let mut r = rng();
        let mut amounts = [7u64, 9];
        amounts[output] = 65536;
        let (mut p, w) = tx_with([amounts[0] + 1, amounts[1] + 1], amounts, 2, [3, 4], &mut r);
        let o = &w.outputs[output];
        p.out_rec[output] = raw_rec(&o.ok, [f(65536), F::ZERO, F::ZERO, F::ZERO], &o.rho);
        let mut ol = [limbs(amounts[0]), limbs(amounts[1])];
        ol[output] = [f(65536), F::ZERO, F::ZERO, F::ZERO];
        let il = [limbs(w.inputs[0].v), limbs(w.inputs[1].v)];
        let m = build_trace_limbs(&p, &w, il, ol, LH);
        assert!(!satisfied(&p, &m, LH), "output {output}");
        assert_eq!(failing_rows(&p, &m), vec![84 + 18 * output + 17], "output {output}");
    }
}

#[test]
fn degree_is_three() {
    let air = SidecarAir::new(7);
    assert_eq!(get_max_constraint_degree::<F, _>(&air, AirLayout::from_air(&air), 128), 3);
}

#[test]
fn fee_changes_are_caught() {
    let (mut p, _, m) = base();
    p.fee += 1;
    assert!(!satisfied(&p, &m, LH));
}

// ---- exhaustive single-cell perturbations ----

#[derive(Clone, Copy, Debug)]
enum Kind {
    Plus1(usize),  // add 1 to a non-permutation, non-boolean column
    Flip(usize),   // boolean column: 0 <-> 1
    Two(usize),    // boolean column: set to 2
    In(usize),     // permutation input cell j, row recomputed
}

/// Offset within an input section, or within an output section, of a row.
fn section(row: usize) -> (Option<usize>, Option<usize>) {
    let i = (row < 84).then(|| row % 42);
    let o = (84..120).contains(&row).then(|| (row - 84) % 18);
    (i, o)
}

/// What the layout (sections 4 to 6) says, from row offsets alone.
fn expected_pinned(row: usize, kind: Kind) -> bool {
    let (i, o) = section(row);
    let ii = |a: usize, b: usize| i.is_some_and(|t| (a..=b).contains(&t));
    let oo = |a: usize, b: usize| o.is_some_and(|t| (a..=b).contains(&t));
    match kind {
        Kind::Plus1(c) if (G1..G1 + 8).contains(&c) => ii(0, 38),
        Kind::Plus1(c) if (G2..G2 + 8).contains(&c) => ii(5, 40),
        Kind::Plus1(c) if c == A_LO || c == A_HI => ii(0, 41),
        Kind::Plus1(c) if (V..V + 4).contains(&c) => ii(4, 20) || oo(1, 17),
        Kind::Plus1(c) if (BAL..BAL + 4).contains(&c) => true,
        Kind::Plus1(c) => panic!("column {c}"),
        Kind::Flip(BIT) => ii(6, 37),
        Kind::Flip(c) if (C..C + 4).contains(&c) => ii(4, 19) || oo(1, 16) || row == 127,
        Kind::Flip(c) if (C + 4..C + 6).contains(&c) => row == 127,
        Kind::Flip(c) => panic!("column {c}"),
        Kind::Two(_) => true,
        Kind::In(_) => ii(0, 41) || oo(0, 2),
    }
}

fn perturb(base: &RowMajorMatrix<F>, row: usize, kind: Kind) -> RowMajorMatrix<F> {
    let mut m = base.clone();
    match kind {
        Kind::Plus1(c) => *cell(&mut m, row, c) += F::ONE,
        Kind::Flip(c) => { let x = cell(&mut m, row, c); *x = F::ONE - *x; }
        Kind::Two(c) => *cell(&mut m, row, c) = f(2),
        Kind::In(j) => {
            *cell(&mut m, row, in_col(j)) += F::ONE;
            recompute(&mut m, row);
        }
    }
    m
}

fn all_perturbations() -> Vec<(usize, Kind)> {
    let mut v = Vec::new();
    for row in 0..128 {
        for c in G1..WIDTH {
            let bool_col = c == BIT || (C..C + 6).contains(&c);
            if bool_col { v.push((row, Kind::Flip(c))); v.push((row, Kind::Two(c))); }
            else { v.push((row, Kind::Plus1(c))); }
        }
        for j in 0..16 { v.push((row, Kind::In(j))); }
    }
    v
}

#[test]
fn every_cell_is_pinned_or_listed_free() {
    let (p, _, base) = base();
    let mut wrong = Vec::new();
    for (row, kind) in all_perturbations() {
        let pinned = !satisfied(&p, &perturb(&base, row, kind), LH);
        if pinned != expected_pinned(row, kind) { wrong.push((row, kind, pinned)); }
    }
    assert!(wrong.is_empty(), "(row, kind, table pinned it) disagreements: {wrong:?}");
}

#[test]
fn every_polynomial_fires() {
    let air = SidecarAir::new(LH);
    let (p, _, base) = base();
    let rep = check_all_constraints(&air, &base, &p.to_values(), None);
    let n_total = rep.total_constraints_per_row;
    let layout = AirLayout::from_air(&sidecar::layout::P2Air::new(p2_constants()));
    let n_p2 = p3_uni_stark::get_symbolic_constraints::<F, _>(&P2Air::new(p2_constants()), layout).len();
    // groups 2..13: 8 (2) + 8 (3) + 8 (4) + 8 (5) + 7 (6) + 10 (7) + 24 (8) + 24 (9) + 6 (10)
    //   + 12 (11) + 12 (12: 4 row_first + 4 step + 4 last row) + 40 (13) = 167
    assert_eq!(n_total - n_p2, 167);
    let mut fired = vec![false; n_total];
    let mut note = |fs: Vec<(usize, usize)>| for (_, c) in fs { fired[c] = true; };
    for (row, kind) in all_perturbations() {
        note(failures(&p, &perturb(&base, row, kind), LH));
    }
    // an interior permutation cell
    let mut m = base.clone();
    *cell(&mut m, 3, 40) += F::ONE;
    note(failures(&p, &m, LH));
    assert!(fired[..n_p2].iter().any(|x| *x), "no permutation constraint fired");
    let never: Vec<usize> = (n_p2..n_total).filter(|c| !fired[*c]).collect();
    assert!(never.is_empty(), "constraints that never fired (index from start of group 2): {:?}",
            never.iter().map(|c| c - n_p2).collect::<Vec<_>>());
}

// ---- trace height (final review, finding C1) ----

/// The review's counterexample: inputs 3 and 0, outputs 0 and 0, fee 3 is valid at height 128. The
/// matrix has 256 rows, two copies of the trace. With `restart_balance` false the second copy's
/// `BAL` is carried on from the first and the fee is changed to 6, so that 2 * (inputs - outputs)
/// = fee but inputs - outputs != fee (the first version of the table accepted this). With it true
/// the matrix is two exact copies of a valid trace and the fee stays 3.
fn doubled(restart_balance: bool) -> (Public, Witness, RowMajorMatrix<F>) {
    let (mut p, w) = tx_with([3, 0], [0, 0], 3, [3, 4], &mut rng());
    let t = build_trace(&p, &w, LH);
    assert!(satisfied(&p, &t, LH));
    let mut v = t.values.clone();
    v.extend_from_slice(&t.values);
    let mut m = RowMajorMatrix::new(v, WIDTH);
    if !restart_balance {
        for r in 128..256 {
            for j in 0..4 {
                let add = t.values[127 * WIDTH + BAL + j];
                *cell(&mut m, r, BAL + j) += add;
            }
        }
        p.fee = 6;
    }
    (p, w, m)
}

/// The library's checker, called directly, so that `satisfied`'s own height test is not involved.
fn raw_failures(p: &Public, m: &RowMajorMatrix<F>) -> Vec<(usize, usize)> {
    check_all_constraints(&SidecarAir::new(LH), m, &p.to_values(), None)
        .failures.iter().map(|x| (x.row, x.constraint)).collect()
}

#[test]
fn repeated_table_is_rejected_by_the_table() {
    let (p, w, m) = doubled(false);
    assert_eq!(m.values.len(), 256 * WIDTH);
    assert_eq!(check(&p, &w), Err(Violation::Unbalanced));
    let f = raw_failures(&p, &m);
    // Index of group 12's first line: 115 lines of groups 2 to 11 follow the permutation's.
    let layout = AirLayout::from_air(&sidecar::layout::P2Air::new(p2_constants()));
    let g12 = p3_uni_stark::get_symbolic_constraints::<F, _>(&P2Air::new(p2_constants()), layout).len() + 115;
    // Row 127 (last row of the first copy) must carry the fee: its balance is 3, the fee 6, so the
    // first last-row line fails. Row 128 (first row of the second copy) must restart: `row_first`
    // times BAL[0] fails. Row 255 passes: the balance 6 is the fee 6, with the same carries.
    assert_eq!(f, vec![(127, g12 + 8), (128, g12)]);
    assert!(!satisfied(&p, &m, LH));
}

#[test]
fn repeated_valid_table_is_harmless() {
    // The repaired table by itself accepts a repetition of a valid transaction, which is why the
    // verifier still checks the height (and why `satisfied` refuses a taller trace).
    let (p, w, m) = doubled(true);
    assert_eq!(check(&p, &w), Ok(()));
    assert!(raw_failures(&p, &m).is_empty());
    assert!(!satisfied(&p, &m, LH));
    assert_eq!(failures(&p, &m, LH), vec![(usize::MAX, usize::MAX)]);
}

#[test]
fn trace_of_the_wrong_height_is_not_satisfying() {
    let (p, w) = tx_with([3, 0], [0, 0], 3, [3, 4], &mut rng());
    assert!(!satisfied(&p, &build_trace(&p, &w, 8), LH));
    assert!(!satisfied(&p, &build_trace(&p, &w, 7), 8));
}
