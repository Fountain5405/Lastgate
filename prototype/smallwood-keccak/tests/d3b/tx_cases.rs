//! Table 8.6 and the edge-amount table of the D3b spec (8.6), reference-check part.
use smallwood_keccak::tx_layout::{Filling, chain, fill};
use smallwood_keccak::tx_ref::*;

pub struct RefCase { pub name: &'static str, pub public: TxPublic, pub witness: TxWitness, pub expected: Result<(), Violation> }

const MAX: u64 = u64::MAX;
const P_G: u64 = 0xFFFF_FFFF_0000_0001;
const MSG: &[u8] = b"D3b KAT message";

fn flip(x: &mut [u8; 32]) { x[0] ^= 1; }

/// Note n of the test data, at position n, with amount v and an empty path.
fn note(n: u8, v: u64) -> TxInput {
    TxInput { sk: kb("note1 s", &[n]), rnd: kb("note1 r", &[n]), nonce: kb("note1 rho", &[n]), v, index: n as u32, path: [[0; 32]; 32] }
}

fn fresh(v: u64) -> TxInput {
    TxInput { sk: [0xEE; 32], rnd: [0xED; 32], nonce: [0xEF; 32], v, index: 0, path: [[0; 32]; 32] }
}

fn record(n: &TxInput) -> [u8; 32] { note_record(&n.sk, &n.rnd, &n.nonce, n.v) }

/// Depth-32 tree with empty leaf 0^32 over `leaves` at positions 0..: its root and the path of `pos`.
fn root_and_path(leaves: &[[u8; 32]], pos: usize) -> ([u8; 32], [[u8; 32]; 32]) {
    let mut nodes = leaves.to_vec();
    let mut empty = [0u8; 32];
    let mut path = [[0u8; 32]; 32];
    let mut p = pos;
    for k in 0..32 {
        path[k] = nodes.get(p ^ 1).copied().unwrap_or(empty);
        let next = nodes.chunks(2).map(|c| h(NODE, &[&c[0][..], &c.get(1).unwrap_or(&empty)[..]].concat())).collect();
        nodes = next;
        empty = h(NODE, &[&empty[..], &empty[..]].concat());
        p >>= 1;
    }
    (nodes[0], path)
}

/// The five notes (amounts 5, v0, 5, v1, 5) in the tree, with optional leaf overrides.
struct Ctx { notes: [TxInput; 5], leaves: Vec<[u8; 32]> }

impl Ctx {
    fn new(v: [u64; 2]) -> Ctx {
        let amounts = [5, v[0], 5, v[1], 5];
        let notes: [TxInput; 5] = std::array::from_fn(|n| note(n as u8, amounts[n]));
        let leaves = notes.iter().map(record).collect();
        Ctx { notes, leaves }
    }
    fn root(&self) -> [u8; 32] { root_and_path(&self.leaves, 0).0 }
    /// `n` claimed at position `pos`, with the path of `pos`.
    fn at(&self, n: &TxInput, pos: u32) -> TxInput {
        TxInput { index: pos, path: root_and_path(&self.leaves, pos as usize).1, ..n.clone() }
    }
    fn stmt(&self, inputs: [TxInput; 2], o: [u64; 2], fee: u64) -> (TxPublic, TxWitness) {
        let outputs = std::array::from_fn(|j| TxOutput { ok: kb("out1 ok", &[j as u8]), v: o[j], nonce: kb("out1 rho", &[j as u8]) });
        let nf = std::array::from_fn(|i| nullifier(&inputs[i].sk, &record(&inputs[i]), inputs[i].index));
        let out_rec = std::array::from_fn(|j| rec(&outputs[j].ok, outputs[j].v, &outputs[j].nonce));
        (TxPublic { tree_root: self.root(), nf, out_rec, fee, msg: MSG.to_vec() }, TxWitness { inputs, outputs })
    }
    /// Inputs are notes 1 and 3 at their own positions.
    fn honest_inputs(&self) -> [TxInput; 2] { [self.at(&self.notes[1], 1), self.at(&self.notes[3], 3)] }
}

fn case(name: &'static str, (public, witness): (TxPublic, TxWitness), expected: Result<(), Violation>) -> RefCase {
    RefCase { name, public, witness, expected }
}

pub fn honest() -> RefCase {
    let c = Ctx::new([70, 30]);
    case("honest", c.stmt(c.honest_inputs(), [60, 39], 1), Ok(()))
}

pub fn cases() -> Vec<RefCase> {
    use Violation::*;
    let c = Ctx::new([70, 30]);
    let hi = || c.honest_inputs();
    let st = |i: [TxInput; 2]| c.stmt(i, [60, 39], 1);
    let with = |k: usize, f: &dyn Fn(&TxInput) -> TxInput| { let mut i = hi(); i[k] = f(&i[k]); i };
    let moved = |k: usize, pos: u32| with(k, &|n| c.at(n, pos));
    let flipped_sk = |k: usize| with(k, &|n| { let mut m = n.clone(); flip(&mut m.sk); m });
    let fresh_at = |k: usize, pos: u32| { let v = hi()[k].v; with(k, &|_| c.at(&fresh(v), pos)) };
    let amounts = |v: [u64; 2], o: [u64; 2], fee: u64| { let c = Ctx::new(v); c.stmt(c.honest_inputs(), o, fee) };
    // A tree whose leaf 1 holds `leaf`, and input 0 (the honest note 1 at position 1) with nf[0] over `leaf`.
    let planted = |leaf: [u8; 32]| {
        let mut c2 = Ctx::new([70, 30]);
        c2.leaves[1] = leaf;
        let i = c2.honest_inputs();
        let (mut p, w) = c2.stmt(i, [60, 39], 1);
        p.nf[0] = nullifier(&w.inputs[0].sk, &leaf, 1);
        (p, w)
    };
    let n1 = &c.notes[1];
    let ak = h(AK, &n1.sk);
    let ok = |ak: &[u8; 32]| h(OK, &[&ak[..], &n1.rnd[..]].concat());
    let rec_of = |ok: &[u8; 32]| rec(ok, n1.v, &n1.nonce);

    let mut v = vec![
        case("inflate_output", c.stmt(hi(), [61, 39], 1), Err(Unbalanced)),
        case("wrong_sk", st(flipped_sk(0)), Err(WrongPath(0))),
        case("wrong_position", st(moved(0, 2)), Err(WrongPath(0))),
        case("wrong_sk_input1", st(flipped_sk(1)), Err(WrongPath(1))),
        case("wrong_position_input1", st(moved(1, 2)), Err(WrongPath(1))),
        case("empty_leaf", st(fresh_at(0, 5)), Err(WrongPath(0))),
        case("not_in_tree", st(fresh_at(0, 1)), Err(WrongPath(0))),
        case("not_in_tree_input1", st(fresh_at(1, 1)), Err(WrongPath(1))),
    ];
    let alias = {
        let mut i = hi();
        i[0].index = 1 + (1 << 31);
        st(i)
    };
    v.push(case("position_alias", alias, Err(WrongPath(0))));
    v.push(case("wraps_u64", amounts([MAX, 2], [1, 0], 0), Err(Unbalanced)));
    v.push(case("wraps_goldilocks", amounts([P_G, 0], [0, 0], 0), Err(Unbalanced)));
    v.push(case("deficit_carry_minus_3", amounts([0, 0], [(1 << 32) - 1; 2], (1 << 32) - 1), Err(Unbalanced)));
    v.push(case("fee_understated", c.stmt(hi(), [60, 39], 0), Err(Unbalanced)));
    for k in 0..2 {
        let (mut p, w) = st(hi());
        p.nf[k] = nullifier(&w.inputs[k].sk, &record(&w.inputs[k]), w.inputs[k].index + 1);
        v.push(case(["wrong_nullifier", "wrong_nullifier_input1"][k], (p, w), Err(WrongMarker(k))));
    }
    let mism = { let (mut p, w) = st(hi()); p.out_rec[1] = record(&w.inputs[0]); (p, w) };
    v.push(case("output_record_mismatch", mism, Err(WrongOutputRecord(1))));
    let mut ok1 = ok(&ak);
    flip(&mut ok1);
    v.push(case("unchained_ok", planted(rec_of(&ok1)), Err(WrongPath(0))));
    let fake = with(0, &|n| { let mut m = n.clone(); flip(&mut m.nonce); m });
    v.push(case("unchained_tree_level6", st(fake), Err(WrongPath(0))));
    let alias_bit = { let mut i = hi(); i[0].index = 0; st(i) };
    v.push(case("mux_alias_bit", alias_bit, Err(WrongPath(0))));
    v.push(case("mux_splice", st(fresh_at(0, 1)), Err(WrongPath(0))));
    let mut ak1 = ak;
    flip(&mut ak1);
    v.push(case("unchained_ak", planted(rec_of(&ok(&ak1))), Err(WrongPath(0))));
    let unchained_mk = {
        let (mut p, w) = st(hi());
        let mut mk = h(MK, &w.inputs[1].sk);
        flip(&mut mk);
        p.nf[1] = h(NF, &[&mk[..], &record(&w.inputs[1])[..], &w.inputs[1].index.to_le_bytes()[..]].concat());
        (p, w)
    };
    v.push(case("unchained_mk", unchained_mk, Err(WrongMarker(1))));
    let mut r2 = record(n1);
    flip(&mut r2);
    v.push(case("unchained_rec", planted(r2), Err(WrongPath(0))));
    v.push(case("lying_input_carry", amounts([70, 30], [60, 41], 1), Err(Unbalanced)));
    v.push(case("lying_input_carry_max", amounts([0, 0], [MAX - 1; 2], 0), Err(Unbalanced)));
    v.push(case("lying_output_carry", amounts([0, 0], [MAX - 1; 2], 0), Err(Unbalanced)));
    v.push(case("wrap_2_65", amounts([0, 0], [MAX, MAX], 2), Err(Unbalanced)));
    let eq = { let (mut p, w) = st(hi()); p.nf[1] = p.nf[0]; (p, w) };
    v.push(case("equal_markers", eq, Err(EqualMarkers)));
    v
}

/// (name, inputs, outputs, fee, expected) of the edge-amount table, honest filling.
pub fn edge_cases() -> Vec<RefCase> {
    use Violation::*;
    let rows: [(&'static str, [u64; 2], [u64; 2], u64, Result<(), Violation>); 8] = [
        ("all_zero", [0, 0], [0, 0], 0, Ok(())),
        ("max_inputs_overflow", [MAX, MAX], [MAX, MAX], 0, Ok(())),
        ("max_with_fee", [MAX, MAX], [MAX, 0], MAX, Ok(())),
        ("carry_to_bit64_both", [MAX, 1], [MAX, 0], 1, Ok(())),
        ("overflow_fee_plus_one", [MAX, MAX], [MAX, MAX], 1, Err(Unbalanced)),
        ("wrap_inputs", [MAX, 1], [0, 0], 0, Err(Unbalanced)),
        ("wrap_outputs", [0, 0], [MAX, 1], 0, Err(Unbalanced)),
        ("all_max", [MAX, MAX], [MAX, MAX], MAX, Err(Unbalanced)),
    ];
    rows.into_iter().map(|(name, v, o, fee, e)| {
        let c = Ctx::new(v);
        case(name, c.stmt(c.honest_inputs(), o, fee), e)
    }).collect()
}

/// c_k := a0_k + a1_k + t_k for k = 1..63 and c_64 := t_64, as the bit vector of `region_bits` (bit k - 1 is c_k).
fn lying_carries(a0: u64, a1: u64, t: u128) -> u64 {
    (1..=64usize).fold(0, |c, k| {
        let bit = if k == 64 { t >> 64 & 1 } else { (a0 >> k & 1) as u128 ^ (a1 >> k & 1) as u128 ^ (t >> k & 1) };
        c | (bit as u64) << (k - 1)
    })
}

/// The forced filling of Table 8.6 (b) for the case `name` (default: `fill` of its witness, then the case's overrides).
pub fn forced(name: &str) -> Filling {
    let case = std::iter::once(honest()).chain(cases()).chain(edge_cases()).find(|c| c.name == name).expect("case");
    let w = &case.witness;
    let mut f = fill(w);
    let honest_levels = || fill(&honest().witness).inputs[0].levels;
    let rec_of = |f: &Filling| rec(&f.inputs[0].ok, w.inputs[0].v, &w.inputs[0].nonce);
    match name {
        "unchained_ok" => {
            flip(&mut f.inputs[0].ok);
            f.inputs[0].levels = chain(rec_of(&f), w.inputs[0].index, &w.inputs[0].path);
        }
        "unchained_ak" => {
            flip(&mut f.inputs[0].ak);
            f.inputs[0].ok = h(OK, &[&f.inputs[0].ak[..], &w.inputs[0].rnd[..]].concat());
            f.inputs[0].levels = chain(rec_of(&f), w.inputs[0].index, &w.inputs[0].path);
        }
        "unchained_mk" => flip(&mut f.inputs[1].mk),
        "unchained_rec" => {
            let mut r = rec_of(&f);
            flip(&mut r);
            f.inputs[0].levels = chain(r, w.inputs[0].index, &w.inputs[0].path);
        }
        "unchained_tree_level6" => f.inputs[0].levels[6..].copy_from_slice(&honest_levels()[6..]),
        "mux_alias_bit" => {
            f.inputs[0].levels = honest_levels();
            f.inputs[0].index = fill(&honest().witness).inputs[0].index ^ 1;
        }
        "mux_splice" => {
            f.inputs[0].levels = honest_levels();
            let rec_fresh = rec_of(&f);
            let l = f.inputs[0].levels[0];
            for x in 0..32 {
                f.inputs[0].levels[0][2][x] = l[0][x] ^ rec_fresh[x];
            }
        }
        "lying_input_carry" => f.c = lying_carries(w.inputs[0].v, w.inputs[1].v, 102),
        "lying_input_carry_max" => f.c = lying_carries(w.inputs[0].v, w.inputs[1].v, (1u128 << 65) - 4),
        "lying_output_carry" => f.e = lying_carries(w.outputs[0].v, w.outputs[1].v, 0),
        _ => {}
    }
    f
}

/// Table 8.6: the instances whose digest differs from its destination, with the number of differing bits.
pub fn fails_instances(name: &str) -> Vec<(usize, u32)> {
    let v: &[(usize, u32)] = match name {
        "wrong_sk" => &[(34, 118)],
        "wrong_position" => &[(34, 136)],
        "wrong_sk_input1" => &[(71, 118)],
        "wrong_position_input1" => &[(71, 124)],
        "empty_leaf" => &[(34, 128)],
        "not_in_tree" => &[(34, 125)],
        "not_in_tree_input1" => &[(71, 139)],
        "position_alias" => &[(34, 111)],
        "wrong_nullifier" => &[(36, 125)],
        "wrong_nullifier_input1" => &[(73, 118)],
        "output_record_mismatch" => &[(75, 118)],
        "unchained_ok" => &[(1, 1)],
        "unchained_tree_level6" => &[(8, 131)],
        "unchained_ak" => &[(0, 1)],
        "unchained_mk" => &[(72, 1)],
        "unchained_rec" => &[(2, 1)],
        "honest" | "inflate_output" | "wraps_u64" | "wraps_goldilocks" | "deficit_carry_minus_3" | "fee_understated" | "mux_alias_bit"
        | "mux_splice" | "lying_input_carry" | "lying_input_carry_max" | "lying_output_carry" | "wrap_2_65" => &[],
        _ => panic!("no instance-level expectation for {name}"),
    };
    v.to_vec()
}

/// Table 8.6 and the edge-amount table: the product-table rows that fail (the "fails only at" column).
/// The mux rows of `mux_alias_bit` and `mux_splice` depend on the test data and are derived from it here.
pub fn fails_rows(name: &str) -> Vec<usize> {
    let differ = |a: &[u8; 32], b: &[u8; 32]| (0..256).filter(|&x| (a[x / 8] ^ b[x / 8]) >> (x % 8) & 1 == 1).collect::<Vec<usize>>();
    match name {
        "mux_alias_bit" => {
            let l = fill(&honest().witness).inputs[0].levels[0];
            differ(&l[0], &l[1])
        }
        "mux_splice" => {
            let real_rec = fill(&honest().witness).inputs[0].levels[0][1];
            let i = &cases().into_iter().find(|c| c.name == name).unwrap().witness.inputs[0];
            differ(&real_rec, &note_record(&i.sk, &i.rnd, &i.nonce, i.v))
        }
        "inflate_output" | "overflow_fee_plus_one" => vec![16_512, 16_577],
        "wraps_u64" | "wrap_inputs" => vec![16_575],
        "wraps_goldilocks" => (16_543..=16_574).chain([16_577]).collect(),
        "deficit_carry_minus_3" => (16_512..=16_542).chain([16_544, 16_577]).collect(),
        "fee_understated" => vec![16_577],
        "lying_input_carry" => vec![16_384],
        "lying_input_carry_max" => (16_385..=16_447).collect(),
        "lying_output_carry" => (16_449..=16_511).collect(),
        "wrap_2_65" => vec![16_576],
        "wrap_outputs" => vec![16_575, 16_576],
        "all_max" => vec![16_575, 16_577],
        "honest" | "wrong_sk" | "wrong_position" | "wrong_sk_input1" | "wrong_position_input1" | "empty_leaf" | "not_in_tree"
        | "not_in_tree_input1" | "position_alias" | "wrong_nullifier" | "wrong_nullifier_input1" | "output_record_mismatch" | "unchained_ok"
        | "unchained_tree_level6" | "unchained_ak" | "unchained_mk" | "unchained_rec" | "all_zero" | "max_inputs_overflow" | "max_with_fee"
        | "carry_to_bit64_both" => Vec::new(),
        _ => panic!("no row-level expectation for {name}"),
    }
}
