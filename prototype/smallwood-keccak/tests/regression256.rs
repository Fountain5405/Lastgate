mod common;
mod d3b;
use common::{c2, hex};
use d3b::pp;
use rand::SeedableRng;
use rand::rngs::StdRng;
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update};
use smallwood_keccak::params::Variant;
use smallwood_keccak::prove_plain;
use std::io::Read;

/// Frozen plain-mode proofs (D3b spec 11): `name length hex(first 32 bytes of SHAKE256(proof))`.
#[test]
fn frozen_plain_proofs() {
    let mut got = Vec::new();
    for (vname, v) in [("zfree", Variant::ZFree), ("zcommitted", Variant::ZCommitted)] {
        let (public, w) = c2();
        let ps = pp(v, 1, 12, 2048);
        let proof = prove_plain(&ps, &public, &w, &mut StdRng::seed_from_u64(1)).unwrap();
        let mut h = [0u8; 32];
        let mut x = Shake256::default();
        x.update(&proof);
        x.finalize_xof().read_exact(&mut h).unwrap();
        got.push(format!("{vname}_c2 {} {}", proof.len(), hex(&h)));
    }
    let want: Vec<&str> = include_str!("regression256.txt").lines().filter(|l| !l.is_empty()).collect();
    assert!(want == got, "regression256 mismatch; computed values:\n{}", got.join("\n"));
}
