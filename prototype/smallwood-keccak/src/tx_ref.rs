//! The D3b transaction statement and its plain reference check (spec 2.1, 2.8).
use rand::Rng;
use sha3::{Digest, Keccak256};

pub const AK: u8 = 0x01;
pub const MK: u8 = 0x02;
pub const OK: u8 = 0x03;
pub const REC: u8 = 0x04;
pub const NF: u8 = 0x05;
pub const NODE: u8 = 0x06;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TxPublic { pub tree_root: [u8; 32], pub nf: [[u8; 32]; 2], pub out_rec: [[u8; 32]; 2], pub fee: u64, pub msg: Vec<u8> }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TxInput { pub sk: [u8; 32], pub rnd: [u8; 32], pub nonce: [u8; 32], pub v: u64, pub index: u32, pub path: [[u8; 32]; 32] }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TxOutput { pub ok: [u8; 32], pub v: u64, pub nonce: [u8; 32] }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TxWitness { pub inputs: [TxInput; 2], pub outputs: [TxOutput; 2] }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation { EqualMarkers, WrongPath(usize), WrongMarker(usize), WrongOutputRecord(usize), Unbalanced }

/// Keccak256(tag || m).
pub fn h(tag: u8, m: &[u8]) -> [u8; 32] {
    Keccak256::digest([&[tag][..], m].concat()).into()
}

pub fn rec(ok: &[u8; 32], v: u64, nonce: &[u8; 32]) -> [u8; 32] {
    h(REC, &[&ok[..], &v.to_le_bytes()[..], &nonce[..]].concat())
}

/// rec(H(OK, H(AK, sk) || rnd), v, nonce).
pub fn note_record(sk: &[u8; 32], rnd: &[u8; 32], nonce: &[u8; 32], v: u64) -> [u8; 32] {
    rec(&h(OK, &[&h(AK, sk)[..], &rnd[..]].concat()), v, nonce)
}

fn climb(mut cur: [u8; 32], index: u32, path: &[[u8; 32]], levels: usize) -> [u8; 32] {
    for (k, sib) in path.iter().take(levels).enumerate() {
        cur = if (index >> k) & 1 == 0 { h(NODE, &[&cur[..], &sib[..]].concat()) } else { h(NODE, &[&sib[..], &cur[..]].concat()) };
    }
    cur
}

pub fn path_root(cur0: [u8; 32], index: u32, path: &[[u8; 32]; 32]) -> [u8; 32] {
    climb(cur0, index, path, 32)
}

/// H(NF, H(MK, sk) || rec || le32(index)).
pub fn nullifier(sk: &[u8; 32], rec: &[u8; 32], index: u32) -> [u8; 32] {
    h(NF, &[&h(MK, sk)[..], &rec[..], &index.to_le_bytes()[..]].concat())
}

/// Spec 2.8, in its order.
pub fn check(p: &TxPublic, w: &TxWitness) -> Result<(), Violation> {
    if p.nf[0] == p.nf[1] { return Err(Violation::EqualMarkers); }
    for (i, n) in w.inputs.iter().enumerate() {
        let r = note_record(&n.sk, &n.rnd, &n.nonce, n.v);
        if path_root(r, n.index, &n.path) != p.tree_root { return Err(Violation::WrongPath(i)); }
        if nullifier(&n.sk, &r, n.index) != p.nf[i] { return Err(Violation::WrongMarker(i)); }
    }
    for (j, o) in w.outputs.iter().enumerate() {
        if rec(&o.ok, o.v, &o.nonce) != p.out_rec[j] { return Err(Violation::WrongOutputRecord(j)); }
    }
    let vin = w.inputs[0].v as u128 + w.inputs[1].v as u128;
    let vout = w.outputs[0].v as u128 + w.outputs[1].v as u128 + p.fee as u128;
    if vin != vout { return Err(Violation::Unbalanced); }
    Ok(())
}

/// C.2's linking: paths below level 31 are given; the level-31 siblings are each other's nodes.
fn link(mut inputs: [TxInput; 2], outputs: [TxOutput; 2], fee: u64, msg: Vec<u8>) -> (TxPublic, TxWitness) {
    let cur: [[u8; 32]; 2] = std::array::from_fn(|i| {
        let n = &inputs[i];
        climb(note_record(&n.sk, &n.rnd, &n.nonce, n.v), n.index, &n.path, 31)
    });
    inputs[0].path[31] = cur[1];
    inputs[1].path[31] = cur[0];
    let tree_root = h(NODE, &[&cur[0][..], &cur[1][..]].concat());
    let nf = std::array::from_fn(|i| {
        let n = &inputs[i];
        nullifier(&n.sk, &note_record(&n.sk, &n.rnd, &n.nonce, n.v), n.index)
    });
    let out_rec = std::array::from_fn(|j| rec(&outputs[j].ok, outputs[j].v, &outputs[j].nonce));
    (TxPublic { tree_root, nf, out_rec, fee, msg }, TxWitness { inputs, outputs })
}

fn rand32<R: Rng>(rng: &mut R) -> [u8; 32] {
    let mut b = [0; 32];
    rng.fill_bytes(&mut b);
    b
}

/// C.2's construction with random values; input amounts below 2^62; the outputs and fee split their sum.
pub fn random_tx<R: Rng>(rng: &mut R, msg_len: usize) -> (TxPublic, TxWitness) {
    let mask = (1u64 << 62) - 1;
    let (v0, v1) = (rng.next_u64() & mask, rng.next_u64() & mask);
    let total = v0 as u128 + v1 as u128;
    let o0 = (rng.next_u64() as u128 % (total + 1)) as u64;
    let fee = (rng.next_u64() as u128 % (total - o0 as u128 + 1)) as u64;
    let o1 = (total - o0 as u128 - fee as u128) as u64;
    let (x0, x1) = (rng.next_u32() & 0x7FFF_FFFF, rng.next_u32() | 0x8000_0000);
    let mut input = |v: u64, index: u32| TxInput {
        sk: rand32(rng), rnd: rand32(rng), nonce: rand32(rng), v, index,
        path: std::array::from_fn(|k| if k < 31 { rand32(rng) } else { [0; 32] }),
    };
    let (i0, i1) = (input(v0, x0), input(v1, x1));
    let mut output = |v: u64| TxOutput { ok: rand32(rng), v, nonce: rand32(rng) };
    let outs = [output(o0), output(o1)];
    let mut msg = vec![0; msg_len];
    rng.fill_bytes(&mut msg);
    link([i0, i1], outs, fee, msg)
}

/// Keccak256("D3b KAT " || label || xs).
#[cfg(feature = "test-instruments")]
pub fn kb(label: &str, xs: &[u8]) -> [u8; 32] {
    Keccak256::digest([&b"D3b KAT "[..], label.as_bytes(), xs].concat()).into()
}

/// The KAT transaction of spec C.2.
#[cfg(feature = "test-instruments")]
pub fn kat_tx() -> (TxPublic, TxWitness) {
    let input = |i: u8, v: u64, index: u32| TxInput {
        sk: kb("s", &[i]), rnd: kb("r", &[i]), nonce: kb("rho", &[i]), v, index,
        path: std::array::from_fn(|k| if k < 31 { kb("sib", &[i, k as u8]) } else { [0; 32] }),
    };
    let output = |j: u8, v: u64| TxOutput { ok: kb("out ok", &[j]), v, nonce: kb("out rho", &[j]) };
    link([input(0, 70, 0x1234_5678), input(1, 30, 0x9ABC_DEF0)], [output(0, 60), output(1, 39)], 1, b"D3b KAT message".to_vec())
}
