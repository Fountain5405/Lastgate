//! SHAKE256 with the prefix and tags of spec 1.6.
use crate::params::Lambda;
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update};
use std::io::Read;

pub const TAG_LEAF: u8 = 0x00;
pub const TAG_NODE: u8 = 0x01;
pub const TAG_RPOLY: u8 = 0x02; // 0x03 is unused and must not be reused
pub const TAG_FS_INIT: u8 = 0x10;
pub const TAG_FS_ABSORB: u8 = 0x11;
pub const TAG_FS_CHAL: u8 = 0x12;

/// XOF(tag, data): the SHAKE256 output stream of PFX || tag || parts.
pub fn xof(lambda: Lambda, tag: u8, parts: &[&[u8]]) -> impl Read + use<> {
    let mut s = Shake256::default();
    s.update(b"M2P-D1-v1");
    s.update(&[lambda.pfx_byte(), tag]);
    for p in parts {
        s.update(p);
    }
    s.finalize_xof()
}

/// H(tag, data): the first D bytes of the XOF.
pub fn h(lambda: Lambda, tag: u8, parts: &[&[u8]]) -> Vec<u8> {
    let mut out = vec![0u8; lambda.digest_len()];
    xof(lambda, tag, parts).read_exact(&mut out).expect("xof is infinite");
    out
}
