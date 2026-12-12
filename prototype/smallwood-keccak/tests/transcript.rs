mod common;

use common::{hex, kat, kat_public, p1};
use smallwood_keccak::field::{I, K};
use smallwood_keccak::hash::*;
use smallwood_keccak::layout::Public;
use smallwood_keccak::params::{ParamSet, Variant};
use smallwood_keccak::transcript::{Stream, Transcript, label, record_challenges};
use std::collections::HashSet;

/// P1 after INIT and ABSORB(ROOT, 32 bytes of 0x11).
fn after_root() -> Transcript {
    let mut t = Transcript::init(&p1(), &kat_public());
    t.absorb(label::ROOT, &[0x11; 32]);
    t
}

fn kstr(k: K) -> String {
    format!("{:x}", k.0)
}

#[test]
fn kat_vectors() {
    for v in [Variant::ZFree, Variant::ZCommitted] {
        for tag in [TAG_LEAF, TAG_NODE, TAG_RPOLY, TAG_FS_INIT, TAG_FS_ABSORB, TAG_FS_CHAL] {
            let name = format!("H.{}.{tag:02x}.abc", v.code());
            assert_eq!(hex(&h(v, tag, &[b"a", b"bc"])), kat(&name), "{name}");
        }
    }
    let t0 = Transcript::init(&p1(), &kat_public());
    assert_eq!(hex(&t0.state()), kat("init.state"));
    let t = after_root();
    assert_eq!(hex(&t.state()), kat("root.state"));
    let gamma: Vec<String> = (0..4).map(|_| ()).scan(t.chal(label::GAMMA), |s, _| Some(format!("{:04x}", s.i().0))).collect();
    assert_eq!(gamma.join(" "), kat("gamma.i"));
    let outpt: Vec<String> = t.chal(label::OUT_PT).ks(2).into_iter().map(kstr).collect();
    assert_eq!(outpt.join(" "), kat("outpt.k"));
    assert_eq!(kstr(t.chalc(0).k()), kat("chalc.0"));
    assert_eq!(kstr(t.chalc(5).k()), kat("chalc.5"));
    assert_eq!(kstr(t.chal(label::LIN_R).k_not_node(12)), kat("linr.k"));
    let set: Vec<String> = t.chal(label::OPEN).leaf_set(2048, 25).iter().map(|j| j.to_string()).collect();
    assert_eq!(set.join(","), kat("open.set"));
    // The recorder sees every CHAL and CHALC: label and first 32 bytes.
    let (_, log) = record_challenges(|| {
        t.chal(label::OUT_PT);
        t.chalc(5);
    });
    let k2 = |a: K, b: K| [a.0.to_le_bytes(), b.0.to_le_bytes()].concat();
    let out = t.chal(label::OUT_PT).ks(2);
    assert_eq!(log.len(), 2);
    assert_eq!((log[0].0, log[0].1.to_vec()), (label::OUT_PT, k2(out[0], out[1])));
    assert_eq!(log[1].0, label::MG_T);
    assert_eq!(log[1].1[..16], t.chalc(5).k().0.to_le_bytes());
}

#[test]
fn chal_is_stateless() {
    let t = after_root();
    let before = t.state();
    assert_eq!(t.chal(label::GAMMA).ks(4), t.chal(label::GAMMA).ks(4));
    assert_eq!(t.chalc(7).ks(4), t.chalc(7).ks(4));
    assert_eq!(t.state(), before);
    assert_ne!(t.chalc(0).k(), t.chalc(1).k());
}

#[test]
fn chalc_is_not_chal() {
    let t = after_root();
    assert_ne!(t.chalc(0).ks(2), t.chal(label::MG_T).ks(2));
}

#[test]
fn labels_distinct() {
    let absorb = [
        label::ROOT, label::HR, label::OUT, label::L1, label::L1_CLAIMS, label::L2, label::MG, label::RS_S,
        label::RSC, label::LIN_Q, label::LIN_V, label::LCS_Q, label::MG_CTR,
    ];
    let chal = [
        label::GAMMA, label::OUT_PT, label::L1_R, label::L2_ALPHA, label::L2_R, label::MERGE_GAMMA, label::MG_R,
        label::RS_R2, label::RSC_R, label::LIN_R, label::LCS_GAMMA, label::OPEN, label::MG_T,
    ];
    assert!(absorb.iter().all(|l| (0x01..=0x0D).contains(l)));
    assert!(chal.iter().all(|l| (0x21..=0x2D).contains(l)));
    assert_eq!(absorb.iter().chain(&chal).collect::<HashSet<_>>().len(), 26);
    assert_eq!(absorb, std::array::from_fn(|i| i as u8 + 1));
    assert_eq!(chal, std::array::from_fn(|i| i as u8 + 0x21));
}

/// SHAKE256 vectors (message, first 64 output bytes) copied from sha3 0.10.9's own test data
/// (tests/data/shake256.blb, a blobby file read with a throwaway script; the 256 records were
/// checked against Python's hashlib). The output of the file's vectors is 512 bytes; the first 64 are kept.
const SHAKE256: [(&str, &str); 3] = [
    ("", "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be"),
    ("1f66ab4185ed9b6375", "7b5562aba86e6329693ce1caab2506af93ad28be4de045e66a7b277c4dc3c2c9e698ad5f6d8826230a38fce87142dd83b28f055fa7a9212f5017374a7eac5bb7"),
    ("eaeed5cdffd89dece455f1", "f772deceff020d1be280e7f93df5056577e78d104cb1e2afd422b021c6206d94af56eb9404f8294403173e4a6932a1576bcc47580b6ce2cc80b20ffb274fac01"),
];

#[test]
fn shake256_known_answer() {
    use sha3::Shake256;
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    for (m, want) in SHAKE256 {
        let msg: Vec<u8> = (0..m.len() / 2).map(|i| u8::from_str_radix(&m[2 * i..2 * i + 2], 16).unwrap()).collect();
        let mut out = [0u8; 64];
        let mut s = Shake256::default();
        s.update(&msg);
        s.finalize_xof().read(&mut out);
        assert_eq!(hex(&out), want);
    }
}

#[test]
fn samplers() {
    let mut s = Stream::from_bytes_TEST_ONLY(vec![0x34, 0x12, 0xff, 0xff, 0x01, 0x00]);
    assert_eq!((s.i(), s.i(), s.i()), (I(0x1234), I(0xffff), I(1)));
    let le = |ks: &[u128]| ks.iter().flat_map(|k| k.to_le_bytes()).collect::<Vec<u8>>();
    let mut s = Stream::from_bytes_TEST_ONLY(le(&[0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10, 7]));
    assert_eq!(s.ks(2), vec![K(0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10), K(7)]);
    // r_lin: K(1) and K(12) are nodes for m = 12, K(13) is not.
    assert_eq!(Stream::from_bytes_TEST_ONLY(le(&[1, 12, 13])).k_not_node(12), K(13));
    assert_eq!(Stream::from_bytes_TEST_ONLY(le(&[0])).k_not_node(12), K(0));
    assert_eq!(Stream::from_bytes_TEST_ONLY(le(&[13, 1])).k_not_node(12), K(13));
    assert_eq!(Stream::from_bytes_TEST_ONLY(le(&[1 << 100, 1])).k_not_node(12), K(1 << 100));
    // E: j = u32le AND (N - 1), repeats skipped, sorted.
    let words: [u32; 8] = [0x1000_0007, 3, 0x7, 0xffff_fff3, 9, 0x8000_0003, 1, 5];
    let b: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    assert_eq!(Stream::from_bytes_TEST_ONLY(b).leaf_set(16, 4), vec![1, 3, 7, 9]);
}

#[test]
fn init_binds_everything() {
    let public = kat_public();
    let base = Transcript::init(&p1(), &public).state();
    let mut seen = HashSet::from([base]);
    let ps = |v, n, phi, nl, s| ParamSet::new(v, n, phi, nl, s).unwrap();
    for q in [
        ps(Variant::ZCommitted, 1, 12, 2048, 23),
        ps(Variant::ZFree, 2, 12, 2048, 23),
        ps(Variant::ZFree, 1, 8, 2048, 23),
        ps(Variant::ZFree, 1, 12, 4096, 23),
        ps(Variant::ZFree, 1, 12, 2048, 24),
    ] {
        assert!(seen.insert(Transcript::init(&q, &public).state()), "{q:?}");
    }
    for byte in 0..64 {
        let mut p = public.clone();
        let lane = if byte < 32 { &mut p.y0[0][byte / 8] } else { &mut p.y1[0][(byte - 32) / 8] };
        *lane ^= 1 << (8 * (byte % 8));
        assert!(seen.insert(Transcript::init(&p1(), &p).state()), "public byte {byte}");
    }
}

/// z-committed, n = 5, phi = 8: pins all 13 INIT word positions and the interleaving of `Public::bytes`.
#[test]
fn init_state_n5() {
    let lanes = |name: &str| -> Vec<[u64; 4]> {
        kat(name)
            .split(',')
            .map(|y| {
                let b: Vec<u8> = (0..32).map(|i| u8::from_str_radix(&y[2 * i..2 * i + 2], 16).unwrap()).collect();
                std::array::from_fn(|l| u64::from_le_bytes(b[8 * l..8 * l + 8].try_into().unwrap()))
            })
            .collect()
    };
    let public = Public { y0: lanes("init2.y0"), y1: lanes("init2.y1") };
    let all: HashSet<[u64; 4]> = public.y0.iter().chain(&public.y1).copied().collect();
    assert_eq!((public.n(), all.len()), (5, 10));
    let ps = ParamSet::best(Variant::ZCommitted, 5, 8, 2048).unwrap();
    assert_eq!(hex(&Transcript::init(&ps, &public).state()), kat("init2.state"));
}
