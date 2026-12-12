//! Poseidon2 (KoalaBear, width 16) hashes; see the layout file, section 1.
use p3_field::PrimeCharacteristicRing;
use p3_symmetric::Permutation;
use std::sync::OnceLock;

pub type F = p3_koala_bear::KoalaBear;
pub type Digest = [F; 8];

pub const TAG_AK: u32 = 1;
pub const TAG_MK: u32 = 2;
pub const TAG_OK: u32 = 3;
pub const TAG_REC: u32 = 4;
pub const TAG_NF: u32 = 5;

pub fn permute(state: [F; 16]) -> [F; 16] {
    static P: OnceLock<p3_koala_bear::Poseidon2KoalaBear<16>> = OnceLock::new();
    P.get_or_init(p3_koala_bear::default_koalabear_poseidon2_16).permute(state)
}

pub fn hs(tag: u32, msg: &[F]) -> Digest {
    assert!(matches!(msg.len(), 8 | 16 | 24), "hs: message length must be 8, 16 or 24");
    let mut st = [F::ZERO; 16];
    st[8] = F::from_u32(tag);
    for block in msg.chunks(8) {
        st[..8].copy_from_slice(block);
        st = permute(st);
    }
    st[..8].try_into().unwrap()
}

pub fn h2(l: &Digest, r: &Digest) -> Digest {
    let mut st = [F::ZERO; 16];
    st[..8].copy_from_slice(l);
    st[8..].copy_from_slice(r);
    permute(st)[..8].try_into().unwrap()
}

pub fn limbs(v: u64) -> [F; 4] {
    core::array::from_fn(|i| F::from_u32(((v >> (16 * i)) & 0xffff) as u32))
}
