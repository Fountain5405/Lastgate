use p3_field::{PrimeCharacteristicRing, PrimeField32};
use smallwood::field::*;
use smallwood::hash::*;
use smallwood::transcript::{Stream, Transcript, label};
use smallwood::{Lambda, Params};
use std::io::Read;

const P: u32 = 2_130_706_433;

fn kat(name: &str) -> &'static str {
    include_str!("kat.txt")
        .lines()
        .find_map(|l| l.strip_prefix(name)?.strip_prefix(' '))
        .unwrap_or_else(|| panic!("no kat {name}"))
}

fn hexs(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn csv<K: Ext>(x: &K) -> String {
    x.coords().iter().map(|c| c.as_canonical_u32().to_string()).collect::<Vec<_>>().join(",")
}

fn words(ws: &[u32]) -> Vec<u8> {
    ws.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn params(l: Lambda) -> Params {
    match l {
        Lambda::L128 => Params::new(l, 4096, 61).unwrap(),
        Lambda::L100 => Params::custom(l, 4096, 61, 26, 24, 14_750 + 66 * 4).unwrap(),
    }
}

fn init(l: Lambda) -> Transcript {
    let p = params(l);
    assert_eq!((p.s_prime, p.eta_decs, p.n), (26, 24, if l == Lambda::L128 { 248 } else { 247 }));
    let pubw: Vec<F> = (0..52).map(F::from_u32).collect();
    Transcript::init_raw(&p, &pubw, 14_750, 14, 66, 58)
}

fn tag(l: Lambda) -> u32 {
    l.bits()
}

#[test]
fn hash_vectors() {
    let hx = |l, t, d: &[u8]| hexs(&h(l, t, &[d]));
    assert_eq!(hx(Lambda::L128, TAG_LEAF, b"abc"), kat("H128.0x00.abc"));
    assert_eq!(hx(Lambda::L100, TAG_RPOLY, b""), kat("H100.0x02.empty"));
    for (l, n) in [(Lambda::L128, 128), (Lambda::L100, 100)] {
        for (t, nm) in [(TAG_LEAF, "leaf"), (TAG_NODE, "node"), (TAG_RPOLY, "rpoly"),
            (TAG_FS_INIT, "fs_init"), (TAG_FS_ABSORB, "fs_absorb"), (TAG_FS_CHAL, "fs_chal")] {
            assert_eq!(hx(l, t, b"abc"), kat(&format!("H{n}.{nm}.abc")));
        }
        // parts are concatenated
        assert_eq!(hexs(&h(l, TAG_LEAF, &[b"a", b"", b"bc"])), hx(l, TAG_LEAF, b"abc"));
        let mut z = vec![0u8; 32];
        z.push(0x26);
        let mut out = [0u8; 64];
        xof(l, TAG_FS_CHAL, &[&z]).read_exact(&mut out).unwrap();
        assert_eq!(hexs(&out), kat(&format!("XOF{n}.0x12.zeros32_0x26.64")));
    }
}

fn chal_k<K: Ext>(t: &Transcript, lab: u8) -> String {
    csv(&t.chal(lab).k::<K>())
}

#[test]
fn challenge_vectors() {
    for l in [Lambda::L128, Lambda::L100] {
        let n = tag(l);
        let t = init(l);
        let mut t1 = t.clone();
        t1.absorb(0x01, &[0x11u8; 32]);
        for lab in [0x21u8, 0x22, 0x23, 0x24, 0x25, 0x26] {
            let (a, b) = if l == Lambda::L128 {
                (chal_k::<K5>(&t, lab), chal_k::<K5>(&t1, lab))
            } else {
                (chal_k::<K4>(&t, lab), chal_k::<K4>(&t1, lab))
            };
            assert_eq!(a, kat(&format!("chal{n}.init.{lab:02x}.k0")), "{n} {lab:x}");
            assert_eq!(b, kat(&format!("chal{n}.after_root.{lab:02x}.k0")), "{n} {lab:x}");
        }
    }
}

#[test]
fn absorb_states_match_kat() {
    // The state after INIT and after ABSORB is checked through the stream it keys:
    // XOF(FS_CHAL, ts || label) must equal the stream recomputed from the KAT states.
    for l in [Lambda::L128, Lambda::L100] {
        let n = tag(l);
        let t = init(l);
        let ts0 = hex_decode(kat(&format!("ts{n}.init")));
        let mut a = [0u8; 32];
        t.chal(0x30).read_exact(&mut a).unwrap();
        let mut b = [0u8; 32];
        xof(l, TAG_FS_CHAL, &[&ts0, &[0x30]]).read_exact(&mut b).unwrap();
        assert_eq!(a, b, "init state {n}");
        for lab in 1u8..=7 {
            let mut t2 = t.clone();
            t2.absorb(lab, &[0x11u8; 32]);
            let ts = hex_decode(kat(&format!("ts{n}.absorb.{lab:02x}")));
            let mut a = [0u8; 32];
            t2.chal(0x30).read_exact(&mut a).unwrap();
            let mut b = [0u8; 32];
            xof(l, TAG_FS_CHAL, &[&ts, &[0x30]]).read_exact(&mut b).unwrap();
            assert_eq!(a, b, "absorb {lab} {n}");
        }
        let mut t2 = t.clone();
        t2.absorb(0x01, &[]);
        let ts = hex_decode(kat(&format!("ts{n}.absorb.empty_0x01")));
        let mut a = [0u8; 32];
        t2.chal(0x30).read_exact(&mut a).unwrap();
        let mut b = [0u8; 32];
        xof(l, TAG_FS_CHAL, &[&ts, &[0x30]]).read_exact(&mut b).unwrap();
        assert_eq!(a, b);
    }
}

fn hex_decode(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

#[test]
fn chal_is_pure_and_labels_differ() {
    let t = init(Lambda::L128);
    let (mut a, mut b) = (t.chal(label::GAMMA), t.chal(label::GAMMA));
    assert!((0..20).all(|_| a.f() == b.f()));
    let mut t1 = t.clone();
    t1.absorb(label::ROOT, &[1; 32]);
    let mut t2 = t.clone();
    t2.absorb(label::HR, &[1; 32]);
    let first = |t: &Transcript| t.chal(label::GAMMA).k::<K5>();
    assert_ne!(first(&t), first(&t1));
    assert_ne!(first(&t1), first(&t2));
    let mut t3 = t.clone();
    t3.absorb(label::ROOT, &[2; 32]);
    assert_ne!(first(&t1), first(&t3));
}

#[test]
fn init_with_public_struct_uses_52_words() {
    use rand::SeedableRng;
    let (public, _) = sidecar::testgen::random_tx(&mut rand::rngs::StdRng::seed_from_u64(3));
    let p = params(Lambda::L128);
    let a = Transcript::init(&p, &public);
    let b = Transcript::init_raw(&p, &public.to_values(), 14_750, 14, 66, 58);
    assert_eq!(public.to_values().len(), 52);
    assert_eq!(a.chal(1).k::<K5>(), b.chal(1).k::<K5>());
}

#[test]
fn stream_f_canonical() {
    let t = init(Lambda::L128);
    let mut s = t.chal(label::GAMMA);
    let (mut lo, mut hi) = (false, false);
    for _ in 0..100_000 {
        let x = s.f().as_canonical_u32();
        assert!(x < P);
        lo |= x < P / 2;
        hi |= x >= P / 2;
    }
    assert!(lo && hi);
}

fn sampling<K: Ext>(d: usize) {
    let mut s = Stream::from_bytes(words(&[2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 9, 8, 7, 6, 5]));
    let x = if d == 5 { s.k_not_123::<K>() } else { Stream::from_bytes(words(&[2, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 9, 8, 7, 6])).k_not_123::<K>() };
    assert_eq!(csv(&x), kat(&format!("sample.rlin{d}.raw_2_1_3_then_9876")));
    assert!(x != K::from_u32(1) && x != K::from_u32(2) && x != K::from_u32(3));
}

/// r_lin is rejected only when it equals the embedded 1, 2 or 3: a first coordinate in {1, 2, 3}
/// with a nonzero higher coordinate is kept.
fn rlin_higher_nonzero<K: Ext>(d: usize) {
    for (c0, at) in [(1u32, 1), (2, 2), (3, d - 1)] {
        let mut v = vec![c0, 0, 0, 0, 0][..d].to_vec();
        v[at] = 9;
        v.extend(vec![5; d]);
        let x = Stream::from_bytes(words(&v)).k_not_123::<K>();
        assert_eq!(csv(&x), kat(&format!("sample.rlin{d}.first{c0}_higher_nonzero")));
        assert_eq!(x.coords()[0], F::from_u32(c0));
    }
}

#[test]
fn sampling_vectors() {
    // F with rejections
    let mut s = Stream::from_bytes(words(&[1, 0x7f000001, 0x80000002, 0xffffffff, 0x7f000000, 4, 5, 6, 7, 8, 9]));
    let v: Vec<String> = (0..8).map(|_| s.f().as_canonical_u32().to_string()).collect();
    assert_eq!(v.join(","), kat("sample.f8.raw_with_rejects"));
    // XOF-fed
    let mut z = vec![0u8; 32];
    z.push(0x26);
    let mk = |l| Stream::from_bytes({
        let mut o = vec![0u8; 4096];
        xof(l, TAG_FS_CHAL, &[&z]).read_exact(&mut o).unwrap();
        o
    });
    let mut s = mk(Lambda::L128);
    let v: Vec<String> = (0..8).map(|_| s.f().as_canonical_u32().to_string()).collect();
    assert_eq!(v.join(","), kat("sample.f8.xof128"));
    let mut s = mk(Lambda::L128);
    for i in 0..3 {
        assert_eq!(csv(&s.k::<K5>()), kat(&format!("sample.k5.xof.{i}")));
    }
    let mut s = mk(Lambda::L100);
    for i in 0..3 {
        assert_eq!(csv(&s.k::<K4>()), kat(&format!("sample.k4.xof.{i}")));
    }
    sampling::<K5>(5);
    sampling::<K4>(4);
    rlin_higher_nonzero::<K5>(5);
    rlin_higher_nonzero::<K4>(4);
    // sets
    let e = Stream::from_bytes(words(&[5, 5 + 1024, 700, 9])).leaf_set(1024, 2);
    assert_eq!(e.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","), kat("sample.E.1024.2.raw"));
    let mut ws: Vec<u32> = (0..40u64).map(|i| ((i * 0x9E3779B1 + 12345) & 0xffff_ffff) as u32).collect();
    ws[5] = ws[2];
    let e = Stream::from_bytes(words(&ws)).leaf_set(4096, 26);
    assert_eq!(e.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","), kat("sample.E.4096.26.raw_with_repeat"));
    let e = mk(Lambda::L128).leaf_set(4096, 26);
    assert_eq!(e.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","), kat("sample.E.4096.26.xof128"));
}

#[test]
fn leaf_set_shape_and_k_not_123_hook() {
    let t = init(Lambda::L128);
    let e = t.chal(label::OPEN).leaf_set(4096, 26);
    assert_eq!(e.len(), 26);
    assert!(e.windows(2).all(|w| w[0] < w[1]));
    assert!(e.iter().all(|&j| j < 4096));
    let mut s = t.chal(label::LIN_R);
    for _ in 0..1000 {
        let x = s.k_not_123::<K5>();
        assert!(![1, 2, 3].iter().any(|&i| x == K5::from_u32(i)));
    }
    // forced first draw 2, then a non-small value
    let x = Stream::from_bytes(words(&[2, 0, 0, 0, 0, 5, 0, 0, 0, 0])).k_not_123::<K5>();
    assert_eq!(csv(&x), "5,0,0,0,0");
}
