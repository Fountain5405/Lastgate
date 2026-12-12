use sidecar::hash::*;
use p3_field::PrimeCharacteristicRing;

fn f(x: u32) -> F { F::from_u32(x) }

#[test]
fn permutation_matches_plonky3_published_vector() {
    // p3-koala-bear 0.8.0, src/poseidon2.rs, test_default_koalabear_poseidon2_width_16
    let input = [894848333, 1437655012, 1200606629, 1690012884, 71131202, 1749206695,
        1717947831, 120589055, 19776022, 42382981, 1831865506, 724844064, 171220207,
        1299207443, 227047920, 1783754913].map(f);
    let expected = [1934285469, 604889435, 133449501, 1026180808, 1830659359, 176667110,
        1391183747, 351743874, 1238264085, 1292768839, 2023573270, 1201586780, 1360691759,
        1230682461, 748270449, 651545025].map(f);
    assert_eq!(permute(input), expected);
}

#[test]
fn hs_one_block_is_one_permutation_with_tag_in_capacity() {
    let m: [F; 8] = core::array::from_fn(|i| f(i as u32 + 10));
    let mut st = [f(0); 16];
    st[..8].copy_from_slice(&m);
    st[8] = f(TAG_AK);
    assert_eq!(hs(TAG_AK, &m)[..], permute(st)[..8]);
}

#[test]
fn hs_second_block_overwrites_rate_and_keeps_capacity() {
    let m: [F; 16] = core::array::from_fn(|i| f(i as u32 + 1));
    let mut st = [f(0); 16];
    st[..8].copy_from_slice(&m[..8]);
    st[8] = f(TAG_OK);
    let mut st = permute(st);
    st[..8].copy_from_slice(&m[8..]);
    assert_eq!(hs(TAG_OK, &m)[..], permute(st)[..8]);
}

#[test]
fn tags_separate_hashes() {
    let m = [f(7); 8];
    assert_ne!(hs(TAG_AK, &m), hs(TAG_MK, &m));
}

#[test]
fn h2_is_truncated_permutation_and_order_matters() {
    let l: Digest = core::array::from_fn(|i| f(i as u32 + 1));
    let r: Digest = core::array::from_fn(|i| f(i as u32 + 100));
    let mut st = [f(0); 16];
    st[..8].copy_from_slice(&l);
    st[8..].copy_from_slice(&r);
    assert_eq!(h2(&l, &r)[..], permute(st)[..8]);
    assert_ne!(h2(&l, &r), h2(&r, &l));
}

#[test]
fn limbs_are_low_first_sixteen_bits() {
    assert_eq!(limbs(0x0004_0003_0002_0001), [f(1), f(2), f(3), f(4)]);
    assert_eq!(limbs(u64::MAX), [f(65535); 4]);
}

#[test]
#[should_panic(expected = "message length must be 8, 16 or 24")]
fn hs_rejects_other_lengths() { let _ = hs(TAG_AK, &[f(0); 7]); }

#[test]
fn tag_constants_are_one_to_five() {
    assert_eq!([TAG_AK, TAG_MK, TAG_OK, TAG_REC, TAG_NF], [1, 2, 3, 4, 5]);
}

#[test]
fn hs_three_blocks_are_three_chained_permutations() {
    let m: [F; 24] = core::array::from_fn(|i| f(i as u32 + 1));
    let mut st = [f(0); 16];
    st[..8].copy_from_slice(&m[..8]);
    st[8] = f(TAG_REC);
    let mut st = permute(st);
    st[..8].copy_from_slice(&m[8..16]);
    let mut st = permute(st);
    st[..8].copy_from_slice(&m[16..]);
    assert_eq!(hs(TAG_REC, &m)[..], permute(st)[..8]);
}
