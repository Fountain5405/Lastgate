mod common;

use common::{Rng, hex, kat};
use smallwood_keccak::hash::*;
use smallwood_keccak::merkle::*;
use smallwood_keccak::params::Variant;
use std::collections::BTreeSet;

const V: Variant = Variant::ZFree;

/// A sorted set of k distinct indices below n.
fn set(rng: &mut Rng, n: usize, k: usize) -> Vec<usize> {
    let mut s = BTreeSet::new();
    while s.len() < k {
        s.insert(rng.u64() as usize % n);
    }
    s.into_iter().collect()
}

fn leaves(n: usize) -> Vec<Digest> {
    (0..n as u32).map(|j| h(V, TAG_LEAF, &[&j.to_le_bytes()])).collect()
}

#[test]
fn path_len_fixed() {
    assert_eq!(path_len(4, &[6, 7]), 3);
    assert_eq!(path_len(4, &[0]), 4);
    assert_eq!(path_len(4, &(0..16).collect::<Vec<_>>()), 0);
}

#[test]
fn roundtrip_and_tamper() {
    let mut rng = Rng(1);
    for (log_n, sizes) in [(4u32, &[1usize, 2, 3][..]), (9, &[1, 2, 3, 25]), (11, &[1, 2, 3, 25])] {
        let n = 1usize << log_n;
        let lv = leaves(n);
        let t = Tree::build(V, lv.clone());
        let root = t.root();
        for &k in sizes {
            for _ in 0..200 {
                let e = set(&mut rng, n, k);
                let sib = t.open(&e);
                assert_eq!(sib.len(), path_len(log_n, &e));
                let ld: Vec<Digest> = e.iter().map(|&i| lv[i]).collect();
                assert_eq!(root_from(V, log_n, &e, &ld, &sib), Some(root));
                // one sibling too few / too many / changed
                assert_eq!(root_from(V, log_n, &e, &ld, &sib[..sib.len() - 1]), None);
                let mut more = sib.clone();
                more.push([0; 32]);
                assert_eq!(root_from(V, log_n, &e, &ld, &more), None);
                let mut s2 = sib.clone();
                s2[rng.u64() as usize % sib.len()][0] ^= 1;
                assert_ne!(root_from(V, log_n, &e, &ld, &s2), Some(root));
                // one leaf digest changed
                let mut l2 = ld.clone();
                l2[rng.u64() as usize % k][3] ^= 0x40;
                assert_ne!(root_from(V, log_n, &e, &l2, &sib), Some(root));
                // another index set of the same size
                let e2 = set(&mut rng, n, k);
                if e2 != e {
                    assert_ne!(root_from(V, log_n, &e2, &ld, &sib), Some(root));
                }
            }
        }
    }
}

#[test]
fn root_from_never_panics() {
    let lv = leaves(16);
    let t = Tree::build(V, lv.clone());
    let e = [3usize, 4, 9];
    let sib = t.open(&e);
    let ld: Vec<Digest> = e.iter().map(|&i| lv[i]).collect();
    assert!(root_from(V, 4, &e, &ld, &sib).is_some());
    for bad in [&[4usize, 3, 9][..], &[3, 3, 9], &[3, 4, 16], &[], &[3, 4]] {
        assert_eq!(root_from(V, 4, bad, &ld, &sib), None, "{bad:?}");
    }
    assert_eq!(root_from(V, 4, &e, &ld[..2], &sib), None);
    for log_n in [0u32, 1, 3, 64, 65, u32::MAX] {
        assert_eq!(root_from(V, log_n, &e, &ld, &sib), None, "{log_n}");
    }
    assert_eq!(root_from(V, 4, &[usize::MAX], &ld[..1], &sib), None);
    assert_eq!(root_from(V, 4, &[], &[], &[]), None);
}

#[test]
fn adjacent_pairs_and_single_leaf() {
    let lv = leaves(16);
    let t = Tree::build(V, lv.clone());
    let e: Vec<usize> = (0..15).collect();
    let sib = t.open(&e);
    assert_eq!(sib.len(), 1);
    assert_eq!(root_from(V, 4, &e, &lv[..15], &sib), Some(t.root()));
    let one = leaves(1);
    let t = Tree::build(V, one.clone());
    assert_eq!(t.root(), one[0]);
    assert_eq!(path_len(0, &[0]), 0);
    assert_eq!(root_from(V, 0, &[0], &one, &[]), Some(t.root()));
}

#[test]
fn statistics_25_of_2048() {
    let mut rng = Rng(0x5EED);
    let (mut sum, mut max) = (0usize, 0usize);
    for _ in 0..2000 {
        let a = path_len(11, &set(&mut rng, 2048, 25));
        sum += a;
        max = max.max(a);
    }
    let mean = sum as f64 / 2000.0;
    assert!((mean - 138.4).abs() <= 1.0, "mean {mean}");
    assert!(max <= 157, "max {max}");
}

#[test]
fn kat_root8_path8() {
    let t = Tree::build(V, leaves(8));
    assert_eq!(hex(&t.root()), kat("merkle.root8"));
    let path: Vec<String> = t.open(&[1, 2, 5]).iter().map(|d| hex(d)).collect();
    assert_eq!(path.join(","), kat("merkle.path8"));
}
