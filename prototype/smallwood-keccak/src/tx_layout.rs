//! The D3b transaction layout: variable region, In_k, trace, pair lists, public parts, forced filling (spec 2.3-2.5, 8.6 (b)).
use crate::keccak::{State, from_bits, round, round_decomposed, to_bits};
use crate::layout::{AffineMaps, PublicParts, Side, Trace, idx, parts_slots, sel};
use crate::params::{LX, OMEGA_V, Shape};
use crate::tx_ref::{AK, MK, NF, NODE, OK, REC, TxPublic, TxWitness, h, rec};

pub const BASE_IN: [usize; 2] = [0, 26_208];
pub const BASE_OUT: [usize; 2] = [52_416, 52_992];
pub const CARRY_C: usize = 53_568;
pub const CARRY_E: usize = 53_632;
pub const PUB: [usize; 6] = [34, 36, 71, 73, 74, 75];
/// w*-position of w-position 0 (16 masks of 256 bits come first).
pub const W0: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind { Ak, Ok, Rec, Node, Mk, Nf, Out }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputFill {
    pub sk: [u8; 32], pub rnd: [u8; 32], pub nonce: [u8; 32], pub ak: [u8; 32], pub ok: [u8; 32], pub mk: [u8; 32],
    pub v: u64, pub index: u32, pub levels: [[[u8; 32]; 3]; 32],
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputFill { pub ok: [u8; 32], pub v: u64, pub nonce: [u8; 32] }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Filling { pub inputs: [InputFill; 2], pub outputs: [OutputFill; 2], pub c: u64, pub e: u64 }

/// 2.3 (a): (kind, i or j, NODE level else 0).
pub fn kind(k: usize) -> (Kind, usize, usize) {
    assert!(k < 76);
    if k >= 74 {
        return (Kind::Out, k - 74, 0);
    }
    let (i, r) = (k / 37, k % 37);
    match r {
        0 => (Kind::Ak, i, 0),
        1 => (Kind::Ok, i, 0),
        2 => (Kind::Rec, i, 0),
        3..=34 => (Kind::Node, i, r - 3),
        35 => (Kind::Mk, i, 0),
        _ => (Kind::Nf, i, 0),
    }
}

/// Message length in bytes, tag included.
pub fn msg_len(kind: Kind) -> usize {
    match kind {
        Kind::Ak | Kind::Mk => 33,
        Kind::Ok | Kind::Node => 65,
        Kind::Nf => 69,
        Kind::Rec | Kind::Out => 73,
    }
}

fn tag(kind: Kind) -> u8 {
    match kind {
        Kind::Ak => AK,
        Kind::Ok => OK,
        Kind::Rec | Kind::Out => REC,
        Kind::Node => NODE,
        Kind::Mk => MK,
        Kind::Nf => NF,
    }
}

// w-positions of 2.4.
fn pos_of(i: usize, off: usize) -> usize { BASE_IN[i] + off }
/// w-position of part `part` of the level-k sibling triple of input i (2.3).
pub fn lvl(i: usize, k: usize, part: usize) -> usize { BASE_IN[i] + 1632 + 768 * k + 256 * part }

/// (state bit x, w-position): the field bits of Table 2.5.1.
fn in_pairs(k: usize) -> Vec<(usize, usize)> {
    let (kd, i, lv) = kind(k);
    let r = |x0: usize, p0: usize, n: usize| (0..n).map(move |q| (x0 + q, p0 + q));
    let b = |off| pos_of(i, off);
    match kd {
        Kind::Ak | Kind::Mk => r(8, b(0), 256).collect(),
        Kind::Ok => r(8, b(768), 256).chain(r(264, b(256), 256)).collect(),
        Kind::Rec => r(8, b(1024), 256).chain(r(264, b(1536), 64)).chain(r(328, b(512), 256)).collect(),
        Kind::Node => r(8, lvl(i, lv, 0), 256).chain(r(264, lvl(i, lv, 1), 256)).collect(),
        Kind::Nf => r(8, b(1280), 256).chain(r(264, lvl(i, 0, 0), 256)).chain(r(264, lvl(i, 0, 2), 256)).chain(r(520, b(1600), 32)).collect(),
        Kind::Out => {
            let o = BASE_OUT[i];
            r(8, o, 256).chain(r(264, o + 256, 64)).chain(r(328, o + 320, 256)).collect()
        }
    }
}

/// (digest bit x < 256, w-position): the committed destinations of Table 2.5.2.
fn out_pairs(k: usize) -> Vec<(usize, usize)> {
    let (kd, i, lv) = kind(k);
    let r = |p0: usize| (0..256).map(move |x| (x, p0 + x));
    match kd {
        Kind::Ak => r(pos_of(i, 768)).collect(),
        Kind::Ok => r(pos_of(i, 1024)).collect(),
        Kind::Mk => r(pos_of(i, 1280)).collect(),
        Kind::Rec => r(lvl(i, 0, 0)).chain(r(lvl(i, 0, 2))).collect(),
        Kind::Node if lv < 31 => r(lvl(i, lv + 1, 0)).chain(r(lvl(i, lv + 1, 2))).collect(),
        _ => Vec::new(),
    }
}

/// The public one-bits of In_k: tag, bit 8 L_k, bit 1087 (sorted).
fn public_in(k: usize) -> Vec<u16> {
    let kd = kind(k).0;
    let mut xs: Vec<u16> = (0..8).filter(|&x| tag(kd) >> x & 1 == 1).collect();
    xs.push(8 * msg_len(kd) as u16);
    xs.push(1087);
    xs
}

fn digest_bits(d: &[u8; 32]) -> Vec<u16> {
    (0..256u16).filter(|&x| d[x as usize / 8] >> (x % 8) & 1 == 1).collect()
}

pub fn tx_parts(public: &TxPublic) -> PublicParts {
    let digest = |k: usize| match k {
        34 | 71 => &public.tree_root,
        36 => &public.nf[0],
        73 => &public.nf[1],
        _ => &public.out_rec[k - 74],
    };
    PublicParts {
        input: (0..76).map(public_in).collect(),
        output: (0..76).map(|k| PUB.contains(&k).then(|| digest_bits(digest(k)))).collect(),
    }
}

/// d = b (L + R), cur_{k+1} = H(NODE, L || R): the (L, R, d) per level.
pub fn chain(cur0: [u8; 32], index: u32, path: &[[u8; 32]; 32]) -> [[[u8; 32]; 3]; 32] {
    let mut cur = cur0;
    std::array::from_fn(|k| {
        let b = index >> k & 1 == 1;
        let (l, r) = if b { (path[k], cur) } else { (cur, path[k]) };
        let d: [u8; 32] = std::array::from_fn(|j| if b { l[j] ^ r[j] } else { 0 });
        cur = h(NODE, &[&l[..], &r[..]].concat());
        [l, r, d]
    })
}

/// Carries c_1..c_64 of a + b; bit k - 1 is c_k.
pub fn ripple(a: u64, b: u64) -> u64 {
    let carry_in = a ^ b ^ a.wrapping_add(b);
    carry_in >> 1 | (((a as u128 + b as u128) >> 64) as u64) << 63
}

/// 8.6 (b) defaults: ak, ok, mk from the committed inputs, levels along the witness's own chain, ripple carries.
pub fn fill(w: &TxWitness) -> Filling {
    let input = |n: &crate::tx_ref::TxInput| {
        let ak = h(AK, &n.sk);
        let ok = h(OK, &[&ak[..], &n.rnd[..]].concat());
        InputFill {
            sk: n.sk, rnd: n.rnd, nonce: n.nonce, ak, ok, mk: h(MK, &n.sk), v: n.v, index: n.index,
            levels: chain(rec(&ok, n.v, &n.nonce), n.index, &n.path),
        }
    };
    Filling {
        inputs: [input(&w.inputs[0]), input(&w.inputs[1])],
        outputs: std::array::from_fn(|j| OutputFill { ok: w.outputs[j].ok, v: w.outputs[j].v, nonce: w.outputs[j].nonce }),
        c: ripple(w.inputs[0].v, w.inputs[1].v),
        e: ripple(w.outputs[0].v, w.outputs[1].v),
    }
}

fn put32(r: &mut [bool], p: usize, b: &[u8; 32]) {
    for q in 0..256 {
        r[p + q] = b[q / 8] >> (q % 8) & 1 == 1;
    }
}

fn put_int(r: &mut [bool], p: usize, v: u64, n: usize) {
    for q in 0..n {
        r[p + q] = v >> q & 1 == 1;
    }
}

/// The 53,696 bits of 2.4.
pub fn region_bits(f: &Filling) -> Vec<bool> {
    let mut r = vec![false; OMEGA_V];
    for (i, n) in f.inputs.iter().enumerate() {
        for (off, v) in [(0, &n.sk), (256, &n.rnd), (512, &n.nonce), (768, &n.ak), (1024, &n.ok), (1280, &n.mk)] {
            put32(&mut r, pos_of(i, off), v);
        }
        put_int(&mut r, pos_of(i, 1536), n.v, 64);
        put_int(&mut r, pos_of(i, 1600), n.index as u64, 32);
        for (k, l) in n.levels.iter().enumerate() {
            for (part, v) in l.iter().enumerate() {
                put32(&mut r, lvl(i, k, part), v);
            }
        }
    }
    for (j, o) in f.outputs.iter().enumerate() {
        put32(&mut r, BASE_OUT[j], &o.ok);
        put_int(&mut r, BASE_OUT[j] + 256, o.v, 64);
        put32(&mut r, BASE_OUT[j] + 320, &o.nonce);
    }
    put_int(&mut r, CARRY_C, f.c, 64);
    put_int(&mut r, CARRY_E, f.e, 64);
    r
}

/// In_k for k < 76: public bits, plus the XOR of the region bits of each field bit's pairs.
pub fn input_blocks(region: &[bool]) -> Vec<State> {
    assert_eq!(region.len(), OMEGA_V);
    (0..76)
        .map(|k| {
            let mut b = vec![false; 1600];
            for x in public_in(k) {
                b[x as usize] = true;
            }
            for (x, p) in in_pairs(k) {
                b[x] ^= region[p];
            }
            from_bits(&b)
        })
        .collect()
}

pub fn tx_trace(blocks: &[State]) -> Trace {
    let states = blocks
        .iter()
        .map(|b| {
            let mut out = [[0u64; 25]; 25];
            out[0] = *b;
            for r in 0..24 {
                let mut s = out[r];
                round(&mut s, r);
                out[r + 1] = s;
            }
            out
        })
        .collect();
    Trace { states }
}

/// w-position of S_{k,g} (2.4).
fn p_s(sh: &Shape, k: usize, g: usize) -> usize {
    OMEGA_V + 1600 * ((sh.phi - 1) * k + g - 1)
}

pub fn tx_witness_bits(sh: &Shape, region: &[bool], tr: &Trace) -> Vec<bool> {
    assert_eq!((region.len(), tr.states.len()), (OMEGA_V, 76));
    let mut w = region.to_vec();
    for st in &tr.states {
        for g in 1..sh.phi {
            w.extend(to_bits(&st[g * sh.d]));
        }
    }
    assert_eq!(w.len(), sh.omega_f);
    w
}

/// Tables 2.5.1 and 2.5.2 and the state pairs, sorted by (slot, w*-position).
pub fn tx_affine_maps(sh: &Shape) -> AffineMaps {
    assert_eq!(sh.n, 76);
    let (mut a_in, mut a_out) = (Vec::new(), Vec::new());
    for k in 0..76 {
        a_in.extend(in_pairs(k).into_iter().map(|(x, p)| (idx(sh, x, 0, k), W0 + p)));
        a_out.extend(out_pairs(k).into_iter().map(|(x, p)| (idx(sh, x, sh.phi - 1, k), W0 + p)));
        for g in 1..sh.phi {
            a_in.extend((0..1600).map(|x| (idx(sh, x, g, k), W0 + p_s(sh, k, g) + x)));
        }
        for g in 0..sh.phi - 1 {
            a_out.extend((0..1600).map(|x| (idx(sh, x, g, k), W0 + p_s(sh, k, g + 1) + x)));
        }
    }
    a_in.sort_unstable();
    a_out.sort_unstable();
    AffineMaps { a_in, a_out }
}

/// (k, slots of instance k where Sel V^c_D != A_out w* + b_out), V^c from A_in w* + b_in by the round maps.
pub fn instance_failures(sh: &Shape, public: &TxPublic, w_star: &[bool]) -> Vec<(usize, u32)> {
    let m = tx_affine_maps(sh);
    let parts = tx_parts(public);
    let eval = |pairs: &[(usize, usize)], mut v: Vec<bool>| {
        for &(s, y) in pairs {
            v[s] ^= w_star[y];
        }
        v
    };
    let v0 = eval(&m.a_in, parts_slots(sh, &parts, Side::In));
    let rhs = eval(&m.a_out, parts_slots(sh, &parts, Side::Out));
    let mut out = Vec::new();
    for k in 0..1usize << sh.l_k {
        let mut bad = 0;
        for g in 0..sh.phi {
            let base = idx(sh, 0, g, k);
            let mut s = v0[base..base + (1 << LX)].to_vec();
            for j in 0..sh.d {
                s = round_decomposed(&s, g * sh.d + j);
            }
            bad += (0..1usize << LX).filter(|&x| (s[x] && sel(sh, base + x)) != rhs[base + x]).count() as u32;
        }
        if bad > 0 {
            out.push((k, bad));
        }
    }
    out
}
