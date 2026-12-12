// Copied from prototype/smallwood/src/hash.rs (D1, commit be5f685). Changes: prefix `M2P-D3a-v1`
// plus the variant byte (spec 1.6) instead of `M2P-D1-v1` plus the lambda byte; `Variant` instead of
// `Lambda`; `h` returns a fixed 32-byte digest.
//! SHAKE256 with the prefix and tags of spec 1.6.
use crate::params::Proto;
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update};
use std::io::Read;

pub const TAG_LEAF: u8 = 0x00;
pub const TAG_NODE: u8 = 0x01;
pub const TAG_RPOLY: u8 = 0x02;
pub const TAG_FS_INIT: u8 = 0x10;
pub const TAG_FS_ABSORB: u8 = 0x11;
pub const TAG_FS_CHAL: u8 = 0x12;

/// PFX of the mode (`Proto::pfx`, spec 1.6); a `Variant` means D3a.
pub fn pfx(p: impl Into<Proto>) -> [u8; 11] {
    p.into().pfx()
}

/// XOF(tag, data): the SHAKE256 output stream of PFX || tag || parts.
pub fn xof<P: Into<Proto>>(p: P, tag: u8, parts: &[&[u8]]) -> impl Read + use<P> {
    let mut s = Shake256::default();
    s.update(&pfx(p));
    s.update(&[tag]);
    for p in parts {
        s.update(p);
    }
    s.finalize_xof()
}

/// H(tag, data): the first 32 bytes of the XOF.
pub fn h(p: impl Into<Proto>, tag: u8, parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    xof(p, tag, parts).read_exact(&mut out).expect("xof is infinite");
    out
}
