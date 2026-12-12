use smallwood::Lambda;
use smallwood::hash::*;
use smallwood::merkle::*;

fn kat(name: &str) -> &'static str {
    include_str!("kat.txt")
        .lines()
        .find_map(|l| l.strip_prefix(name)?.strip_prefix(' '))
        .unwrap_or_else(|| panic!("no kat {name}"))
}

fn hexs(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Fixed-seed splitmix64.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn set(&mut self, n: usize, k: usize) -> Vec<usize> {
        let mut s = std::collections::BTreeSet::new();
        while s.len() < k {
            s.insert(self.next() as usize % n);
        }
        s.into_iter().collect()
    }
}

fn leaves(l: Lambda, n: usize) -> Vec<Vec<u8>> {
    (0..n as u32).map(|j| h(l, TAG_LEAF, &[&[j as u8, (j >> 8) as u8]])).collect()
}

const L: Lambda = Lambda::L128;

#[test]
fn path_len_fixed() {
    assert_eq!(path_len(4, &[6, 7]), 3);
    assert_eq!(path_len(4, &[0]), 4);
    assert_eq!(path_len(4, &(0..16).collect::<Vec<_>>()), 0);
}

#[test]
fn roundtrip_and_tamper() {
    let mut rng = Rng(1);
    for log_n in [4u32, 10, 12] {
        let n = 1usize << log_n;
        let lv = leaves(L, n);
        let t = Tree::build(L, lv.clone());
        for k in [1usize, 2, 3, 26].into_iter().filter(|&k| k <= n / 2) {
            for _ in 0..200 {
                let e = rng.set(n, k);
                let sib = t.open(&e);
                assert_eq!(sib.len(), path_len(log_n, &e));
                let ld: Vec<Vec<u8>> = e.iter().map(|&i| lv[i].clone()).collect();
                let root = root_from(L, log_n, &e, &ld, &sib);
                assert_eq!(root.as_deref(), Some(t.root()));
                // one sibling too few / too many
                if !sib.is_empty() {
                    assert_eq!(root_from(L, log_n, &e, &ld, &sib[..sib.len() - 1]), None);
                    let mut s2 = sib.clone();
                    s2[0][0] ^= 1;
                    assert_ne!(root_from(L, log_n, &e, &ld, &s2).as_deref(), Some(t.root()));
                }
                let mut more = sib.clone();
                more.push(vec![0; L.digest_len()]);
                assert_eq!(root_from(L, log_n, &e, &ld, &more), None);
                // one leaf digest changed
                let mut l2 = ld.clone();
                let j = rng.next() as usize % k;
                l2[j][3] ^= 0x40;
                assert_ne!(root_from(L, log_n, &e, &l2, &sib).as_deref(), Some(t.root()));
                // another index set of the same size
                let mut e2 = rng.set(n, k);
                if e2 == e {
                    e2 = vec![0; 0];
                }
                if e2.len() == k {
                    assert_ne!(root_from(L, log_n, &e2, &ld, &sib).as_deref(), Some(t.root()));
                }
            }
        }
    }
}

#[test]
fn root_from_never_panics() {
    let lv = leaves(L, 16);
    let t = Tree::build(L, lv.clone());
    let e = [3usize, 4, 9];
    let sib = t.open(&e);
    let ld: Vec<Vec<u8>> = e.iter().map(|&i| lv[i].clone()).collect();
    assert!(root_from(L, 4, &e, &ld, &sib).is_some());
    for bad in [&[4usize, 3, 9][..], &[3, 3, 9], &[3, 4, 16], &[], &[3, 4]] {
        assert_eq!(root_from(L, 4, bad, &ld, &sib), None, "{bad:?}");
    }
    assert_eq!(root_from(L, 4, &e, &ld[..2], &sib), None);
    let mut short = ld.clone();
    short[1].pop();
    assert_eq!(root_from(L, 4, &e, &short, &sib), None);
    let mut s2 = sib.clone();
    s2[0].push(0);
    assert_eq!(root_from(L, 4, &e, &ld, &s2), None);
    for log_n in [0u32, 64, 65, u32::MAX] {
        assert_eq!(root_from(L, log_n, &e, &ld, &sib), None);
    }
    assert_eq!(root_from(L, 4, &[], &[], &[]), None);
}

#[test]
fn adjacent_pairs_agree() {
    let lv = leaves(L, 16);
    let t = Tree::build(L, lv.clone());
    let e: Vec<usize> = vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14];
    let sib = t.open(&e);
    assert_eq!(sib.len(), 1);
    let ld: Vec<Vec<u8>> = e.iter().map(|&i| lv[i].clone()).collect();
    assert_eq!(root_from(L, 4, &e, &ld, &sib).as_deref(), Some(t.root()));
}

#[test]
fn single_leaf_tree() {
    let lv = leaves(L, 1);
    let t = Tree::build(L, lv.clone());
    assert_eq!(t.root(), &lv[0][..]);
    assert_eq!(path_len(0, &[0]), 0);
    assert_eq!(root_from(L, 0, &[0], &lv, &[]).as_deref(), Some(t.root()));
}

#[test]
fn kat_values() {
    for (l, n) in [(Lambda::L128, 128), (Lambda::L100, 100)] {
        let lv: Vec<Vec<u8>> = (0..16u8).map(|j| h(l, TAG_LEAF, &[&[j]])).collect();
        assert_eq!(hexs(&lv[0]), kat(&format!("merkle{n}.leaf.0")));
        assert_eq!(hexs(&h(l, TAG_NODE, &[&lv[0], &lv[1]])), kat(&format!("merkle{n}.node.u0u1")));
        assert_eq!(hexs(Tree::build(l, lv).root()), kat(&format!("merkle{n}.root16")));
    }
    let t = Tree::build(L, leaves(L, 16));
    let e = [5usize, 6, 12];
    assert_eq!(path_len(4, &e).to_string(), kat("merkle.count.16.5_6_12"));
    assert_eq!(path_len(4, &[6, 7]).to_string(), kat("merkle.count.16.6_7"));
    let want: Vec<Vec<u8>> = kat("merkle.scan.16.5_6_12")
        .split(',')
        .map(|p| {
            let (lvl, x) = p.split_once(':').unwrap();
            t.node(lvl.parse().unwrap(), x.parse().unwrap()).to_vec()
        })
        .collect();
    assert_eq!(t.open(&e), want);
    // N = 4096, s' = 26 set from the XOF stream of kat.py
    let big = hash_stream();
    let e = sample_set(&big, 4096, 26);
    assert_eq!(path_len(12, &e).to_string(), kat("merkle.count.4096.26.xof128"));
}

fn hash_stream() -> Vec<u8> {
    use std::io::Read;
    let mut x = xof(L, TAG_FS_CHAL, &[&[0u8; 32], &[0x26]]);
    let mut b = vec![0u8; 4096];
    x.read_exact(&mut b).unwrap();
    b
}

fn sample_set(stream: &[u8], n: usize, count: usize) -> Vec<usize> {
    let mut s = std::collections::BTreeSet::new();
    let mut pos = 0;
    while s.len() < count {
        let w = u32::from_le_bytes(stream[pos..pos + 4].try_into().unwrap());
        pos += 4;
        s.insert(w as usize & (n - 1));
    }
    s.into_iter().collect()
}

#[test]
fn statistics_26_of_4096() {
    let mut rng = Rng(0x5EED);
    let (mut sum, mut max) = (0usize, 0usize);
    for _ in 0..2000 {
        let a = path_len(12, &rng.set(4096, 26));
        sum += a;
        max = max.max(a);
    }
    let mean = sum as f64 / 2000.0;
    assert!((mean - 168.0).abs() <= 1.0, "mean {mean}");
    assert!(max <= 188, "max {max}");
}
