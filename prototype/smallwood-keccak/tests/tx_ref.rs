mod common;
mod d3b;
use d3b::hex32 as hex;
use d3b::tx_cases::{cases, edge_cases, honest};
use rand::SeedableRng;
use rand::rngs::StdRng;
use sha3::{Digest, Keccak256};
use smallwood_keccak::tx_ref::*;

#[test]
fn keccak256_c2() {
    assert_eq!(<[u8; 32]>::from(Keccak256::digest(b"")), hex("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"));
    assert_eq!(<[u8; 32]>::from(Keccak256::digest(b"abc")), hex("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"));
}

#[test]
fn kat_witness_c2() {
    let (p, w) = kat_tx();
    let got = [w.inputs[0].sk, w.inputs[0].rnd, w.inputs[0].nonce, w.inputs[1].sk, w.inputs[1].rnd, w.inputs[1].nonce,
        w.outputs[0].ok, w.outputs[0].nonce, w.outputs[1].ok, w.outputs[1].nonce,
        p.tree_root, p.nf[0], p.nf[1], p.out_rec[0], p.out_rec[1]];
    let want = [
        "2f5d256198c78c8ed24f8b5755a865195071bb959d9c79ca349193964efe1a8f",
        "5819c0186140d2e6aad60f438709b548e157cfc15b1e7ab647ea82a9668d1299",
        "af47193ee83599aa1ffe429d1c129dc98d198652db62b92f0638424682e4060d",
        "a5f2daf807f6a56c221eda081c0c9d8e3497e68a92b46fe7e686df0d67c50580",
        "4999acf70374adff8a42b3998e15cd1c653de391c055091de3598e694ab31b15",
        "c04bea2cf4bcfac26b9d3d8388ea4029b553f531b5d2ed88a531cabc567bd216",
        "0b232b424922a243bfe00428595debbbc443f5165d57606b01f3cfda654aca1f",
        "ee1a87a05c862a628ab83f4878e128c8ee0cb580c0897a8bccdf9bbc22e081c1",
        "cb96d98d7f215cc86ffcb53266b959308ee61b8ebbdb8836034d9ec6924c2f83",
        "470b78e107cf64ac84ea10c62d8a63a1f363a9e0e8eaea9e41b2e6d7866d9342",
        "d5fbbc23ac6ca3fb9497b17e946e76483fa9a84bccfb2990bcb3cf14601eebfd",
        "f9a3a5026c9194ef3ff1c359a291b233b9339a631d014f9b87784de1ffa3a107",
        "60f59011721926681fb8091e8721698aee7980187a06b8ef52fd0820ad9082bc",
        "0ab0135d99939621492e99c16d7d9725d8484face50eca8f6751fd6871b5514c",
        "a45b85615836b8acc7c24fbdb1f39b4f4574041ef699efade43965dd8f64e11c",
    ];
    for (g, h) in got.iter().zip(want) { assert_eq!(*g, hex(h)); }
    assert_eq!((w.inputs[0].v, w.inputs[1].v, w.inputs[0].index, w.inputs[1].index), (70, 30, 0x1234_5678, 0x9ABC_DEF0));
    assert_eq!((w.outputs[0].v, w.outputs[1].v, p.fee, p.msg.as_slice()), (60, 39, 1, &b"D3b KAT message"[..]));
    assert_eq!(check(&p, &w), Ok(()));
}

/// The 76 digests in instance order (spec 2.3 (a)), with the message length of each.
#[test]
fn kat_digests_c2() {
    let (p, w) = kat_tx();
    let mut got: Vec<(usize, [u8; 32])> = vec![];
    for n in &w.inputs {
        let ak = h(AK, &n.sk);
        let ok = h(OK, &[&ak[..], &n.rnd[..]].concat());
        let r = rec(&ok, n.v, &n.nonce);
        got.push((33, ak));
        got.push((65, ok));
        got.push((73, r));
        let mut cur = r;
        for k in 0..32 {
            cur = if (n.index >> k) & 1 == 0 { h(NODE, &[&cur[..], &n.path[k][..]].concat()) } else { h(NODE, &[&n.path[k][..], &cur[..]].concat()) };
            got.push((65, cur));
        }
        got.push((33, h(MK, &n.sk)));
        got.push((69, nullifier(&n.sk, &r, n.index)));
    }
    for o in &w.outputs { got.push((73, rec(&o.ok, o.v, &o.nonce))); }
    let want: Vec<(usize, [u8; 32])> = include_str!("tx_kat.txt").lines().enumerate().map(|(k, l)| {
        let f: Vec<&str> = l.split(' ').collect();
        assert_eq!(f[0].parse::<usize>().unwrap(), k);
        (f[1].parse().unwrap(), hex(f[2]))
    }).collect();
    assert_eq!(want.len(), 76);
    assert_eq!(got, want);
    assert_eq!(got[34].1, p.tree_root);
}

#[test]
fn table_8_6_reference() {
    let cs = cases();
    assert_eq!(cs.len(), 28);
    for c in &cs { assert_eq!(check(&c.public, &c.witness), c.expected, "{}", c.name); }
    let h = honest();
    assert_eq!(check(&h.public, &h.witness), Ok(()));
}

#[test]
fn edge_amounts_reference() {
    let cs = edge_cases();
    assert_eq!(cs.len(), 8);
    for c in &cs { assert_eq!(check(&c.public, &c.witness), c.expected, "{}", c.name); }
}

#[test]
fn random_tx_valid() {
    for seed in 0..20 {
        for msg_len in [0, 40] {
            let (p, w) = random_tx(&mut StdRng::seed_from_u64(seed), msg_len);
            assert_eq!(p.msg.len(), msg_len);
            assert_eq!(check(&p, &w), Ok(()));
            assert!(w.inputs[0].index < 1 << 31 && w.inputs[1].index >= 1 << 31);
        }
    }
}
