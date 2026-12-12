mod common;
mod d3b;
use common::Rng;
use d3b::tx_cases::{cases, fails_instances, forced, honest};
use d3b::{hex32, mle256, rk256, shape};
use smallwood_keccak::field::{K256, eq_table};
use smallwood_keccak::keccak::{State, f1600};
use smallwood_keccak::merge::{MergeClaim, a_table_claims};
use smallwood_keccak::sumcheck::Form;
use smallwood_keccak::layout::{Side, Trace, layer_values, parts_slots, parts_tilde, sel, w_star_ext};
use smallwood_keccak::params::Shape;
use smallwood_keccak::tx_layout::*;
use smallwood_keccak::tx_ref::*;

fn bit(b: &[u8; 32], q: usize) -> bool {
    b[q / 8] >> (q % 8) & 1 == 1
}

struct Built { region: Vec<bool>, blocks: Vec<State>, tr: Trace, w: Vec<bool>, ws: Vec<bool> }

fn build(sh: &Shape, f: &Filling) -> Built {
    let region = region_bits(f);
    let blocks = input_blocks(&region);
    let tr = tx_trace(&blocks);
    let w = tx_witness_bits(sh, &region, &tr);
    let ws = w_star_ext::<K256>(sh, &w, &[K256::ZERO; 16]);
    Built { region, blocks, tr, w, ws }
}

/// (A w* + b)(slot) for every slot.
fn apply(pairs: &[(usize, usize)], ws: &[bool], mut b: Vec<bool>) -> Vec<bool> {
    for &(s, y) in pairs {
        b[s] ^= ws[y];
    }
    b
}

fn bytes_of(s: &State) -> Vec<u8> {
    s.iter().flat_map(|l| l.to_le_bytes()).collect()
}

/// The messages M_k of 2.3 (a), written out independently of the layout code.
fn messages(w: &TxWitness) -> Vec<Vec<u8>> {
    let mut m = Vec::new();
    for n in &w.inputs {
        let ak = h(AK, &n.sk);
        let ok = h(OK, &[&ak[..], &n.rnd[..]].concat());
        let rec0 = rec(&ok, n.v, &n.nonce);
        m.push([&[AK][..], &n.sk[..]].concat());
        m.push([&[OK][..], &ak[..], &n.rnd[..]].concat());
        m.push([&[REC][..], &ok[..], &n.v.to_le_bytes()[..], &n.nonce[..]].concat());
        let mut cur = rec0;
        for k in 0..32 {
            let (l, r) = if n.index >> k & 1 == 0 { (cur, n.path[k]) } else { (n.path[k], cur) };
            let msg = [&[NODE][..], &l[..], &r[..]].concat();
            cur = h(NODE, &msg[1..]);
            m.push(msg);
        }
        m.push([&[MK][..], &n.sk[..]].concat());
        m.push([&[NF][..], &h(MK, &n.sk)[..], &rec0[..], &n.index.to_le_bytes()[..]].concat());
    }
    for o in &w.outputs {
        m.push([&[REC][..], &o.ok[..], &o.v.to_le_bytes()[..], &o.nonce[..]].concat());
    }
    m
}

#[test]
fn kat_blocks_c2() {
    let (_, w) = kat_tx();
    let sh = shape(4);
    let b = build(&sh, &fill(&w));
    let msgs = messages(&w);
    assert_eq!(msgs.len(), 76);
    assert_eq!(b.blocks.len(), 76);
    let lens = [33, 65, 73, 65, 33, 69, 73];
    let kinds = [Kind::Ak, Kind::Ok, Kind::Rec, Kind::Node, Kind::Mk, Kind::Nf, Kind::Out];
    for (k, m) in msgs.iter().enumerate() {
        let mut want = vec![0u8; 200];
        want[..m.len()].copy_from_slice(m);
        want[m.len()] = 0x01;
        want[135] |= 0x80;
        assert_eq!(bytes_of(&b.blocks[k]), want, "In_{k}");
        let (kd, _, _) = kind(k);
        assert_eq!(msg_len(kd), m.len());
        assert_eq!(lens[kinds.iter().position(|x| *x == kd).unwrap()], m.len());
        let mut s = b.blocks[k];
        f1600(&mut s);
        let row = include_str!("tx_kat.txt").lines().nth(k).unwrap().split(' ').collect::<Vec<_>>();
        assert_eq!(bytes_of(&s)[..32], hex32(row[2]), "digest {k}");
    }
}

#[test]
fn region_layout_2_4() {
    let (p, w) = kat_tx();
    let sh = shape(4);
    let f = fill(&w);
    let b = build(&sh, &f);
    let r = &b.region;
    assert_eq!(r.len(), 53_696);
    for q in 0..256 {
        assert_eq!(r[q], bit(&w.inputs[0].sk, q));
        assert_eq!(r[26_208 + 1632 + 768 * 31 + q], bit(&w.inputs[1].path[31], q), "L_1,31 bit {q}");
        assert_eq!(r[52_992 + q], bit(&w.outputs[1].ok, q));
    }
    assert_eq!(r[26_208 + 1600], w.inputs[1].index & 1 == 1);
    for q in 0..32 {
        assert_eq!(r[26_208 + 1600 + q], w.inputs[1].index >> q & 1 == 1);
    }
    let (a, b2) = (w.inputs[0].v as u128, w.inputs[1].v as u128);
    let c = a ^ b2 ^ (a + b2);
    let (oa, ob) = (w.outputs[0].v as u128, w.outputs[1].v as u128);
    let e = oa ^ ob ^ (oa + ob);
    for k in 1..=64 {
        assert_eq!(r[53_568 + k - 1], c >> k & 1 == 1, "c_{k}");
        assert_eq!(r[53_632 + k - 1], e >> k & 1 == 1, "e_{k}");
    }
    assert!(r[53_568 + 1] && !r[53_568]);
    assert!(!r[53_695]);
    assert_eq!(b.w.len(), 418_496);
    assert_eq!(b.w[..53_696], r[..]);
    for (pos, x) in b.w.iter().enumerate() {
        assert_eq!(b.ws[4096 + pos], *x);
    }
    assert!(b.ws[..4096].iter().all(|x| !x));
    // The public digests of the statement equal the digests of the permutations.
    let mut s = b.blocks[34];
    f1600(&mut s);
    assert_eq!(bytes_of(&s)[..32], p.tree_root);
}

#[test]
fn maps_counts_c3() {
    let (p, _) = kat_tx();
    for (phi, a_in, a_out) in [(4, 403_520, 399_104), (1, 38_720, 34_304), (3, 38_720 + 2 * 121_600, 34_304 + 2 * 121_600)] {
        let sh = shape(phi);
        let m = tx_affine_maps(&sh);
        assert_eq!((m.a_in.len(), m.a_out.len()), (a_in, a_out), "phi {phi}");
        for pairs in [&m.a_in, &m.a_out] {
            assert!(pairs.windows(2).all(|w| w[0] < w[1]), "sorted by slot, no repeated pair");
            assert!(pairs.iter().all(|&(_, y)| y >= 4096 && y < 4096 + sh.omega_f));
        }
        let g0 = m.a_in.iter().filter(|&&(s, _)| s >> 11 & ((1 << sh.l_g) - 1) == 0).count();
        assert_eq!(g0, 38_720);
        let digest = m.a_out.iter().filter(|&&(s, _)| s >> 11 & ((1 << sh.l_g) - 1) == phi - 1).count();
        assert_eq!(digest, 34_304);
    }
    let sh = shape(4);
    let parts = tx_parts(&p);
    let (bi, bo) = (parts_slots(&sh, &parts, Side::In), parts_slots(&sh, &parts, Side::Out));
    let ones = |v: &[bool], f: &dyn Fn(usize) -> bool| v.iter().enumerate().filter(|&(s, &x)| x && f(s)).count();
    let (k_of, g_of) = (|s: usize| s >> 13, |s: usize| s >> 11 & 3);
    assert_eq!(ones(&bi, &|_| true), 125_928);
    assert_eq!(ones(&bi, &|s| k_of(s) < 76 && g_of(s) == 0), 296);
    assert_eq!(ones(&bi, &|s| k_of(s) < 76 && g_of(s) != 0), 0);
    assert_eq!(ones(&bo, &|_| true), 133_022);
    assert_eq!(ones(&bo, &|s| k_of(s) >= 76), 132_236);
}

fn slot_level(phi: usize) {
    let (p, w) = kat_tx();
    let sh = shape(phi);
    let b = build(&sh, &fill(&w));
    let m = tx_affine_maps(&sh);
    let parts = tx_parts(&p);
    let v0 = apply(&m.a_in, &b.ws, parts_slots(&sh, &parts, Side::In));
    assert!(v0 == layer_values(&sh, &b.tr, 0), "A_in w* + b_in != V_0");
    let out = apply(&m.a_out, &b.ws, parts_slots(&sh, &parts, Side::Out));
    let vd = layer_values(&sh, &b.tr, sh.d);
    let sel_vd: Vec<bool> = vd.iter().enumerate().map(|(s, &x)| x && sel(&sh, s)).collect();
    assert!(sel_vd == out, "Sel V_D != A_out w* + b_out");
}

#[test]
fn slot_level_phi4_c3() {
    slot_level(4);
}

#[test]
fn slot_level_phi3() {
    slot_level(3);
}

#[test]
fn b_tilde_c4() {
    let (p, w) = kat_tx();
    let sh = shape(4);
    let b = build(&sh, &fill(&w));
    let m = tx_affine_maps(&sh);
    let parts = tx_parts(&p);
    let (b_in, b_out) = (parts_slots(&sh, &parts, Side::In), parts_slots(&sh, &parts, Side::Out));
    let (a_in_w, a_out_w) = (apply(&m.a_in, &b.ws, vec![false; 1 << 20]), apply(&m.a_out, &b.ws, vec![false; 1 << 20]));
    let mut rng = Rng(0xB7);
    let dot = |v: &[bool], t: &[K256]| v.iter().zip(t).filter(|(b, _)| **b).fold(K256::ZERO, |a, (_, e)| a + *e);
    for _ in 0..100 {
        let rho: Vec<K256> = (0..20).map(|_| rk256(&mut rng)).collect();
        let t = eq_table(&rho);
        assert_eq!(parts_tilde(&sh, &parts, Side::In, &rho), dot(&b_in, &t));
        assert_eq!(parts_tilde(&sh, &parts, Side::Out, &rho), dot(&b_out, &t));
    }
    // C.4 pair sums: sum_y a(y) w*(y), a(y) from the factorised claim tables of merge.rs, against mle256 of the slot vector A w*.
    // d_{i,0} = 0 in the KAT; only NODE digest slots carry nonzero d.
    let wsk: Vec<K256> = b.ws.iter().map(|&x| if x { K256::ONE } else { K256::ZERO }).collect();
    for _ in 0..3 {
        let rho: Vec<K256> = (0..20).map(|_| rk256(&mut rng)).collect();
        assert_eq!(mle256(&b_in, &rho), parts_tilde(&sh, &parts, Side::In, &rho));
        assert_eq!(mle256(&b_out, &rho), parts_tilde(&sh, &parts, Side::Out, &rho));
        for (pairs, v) in [(&m.a_in, &a_in_w), (&m.a_out, &a_out_w)] {
            let claim = MergeClaim { weight: K256::ONE, point: &rho, low_bits: 11, pairs, value: Form::constant(K256::ZERO) };
            let a = a_table_claims(sh.l_w, &[K256::ONE], &[claim]);
            let lhs = a.iter().zip(&wsk).fold(K256::ZERO, |acc, (&x, &y)| acc + x * y);
            assert_eq!(lhs, mle256(v, &rho));
        }
    }
}

#[test]
fn forced_instances_8_6b() {
    let sh = shape(4);
    let h = honest();
    let all: Vec<_> = std::iter::once(h).chain(cases()).filter(|c| c.name != "equal_markers").collect();
    assert_eq!(all.len(), 28);
    for c in all {
        let b = build(&sh, &forced(c.name));
        let got = instance_failures(&sh, &c.public, &b.ws);
        assert_eq!(got, fails_instances(c.name), "{}", c.name);
    }
}
