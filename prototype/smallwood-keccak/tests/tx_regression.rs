mod common;
mod d3b;
use common::{hex, seeded};
use d3b::chosen;
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update};
use smallwood_keccak::prove_tx;
use smallwood_keccak::tx_ref::kat_tx;
use std::io::Read;

/// The frozen transaction proof (D3b spec C.7): `kat length hex(first 32 bytes of SHAKE256(proof))`, seed 1.
#[test]
fn frozen_tx_proof() {
    let (public, w) = kat_tx();
    let proof = prove_tx(&chosen(), &public, &w, &mut seeded(1)).unwrap();
    let mut h = [0u8; 32];
    let mut x = Shake256::default();
    x.update(&proof);
    x.finalize_xof().read_exact(&mut h).unwrap();
    let got = format!("kat {} {}", proof.len(), hex(&h));
    let want: Vec<&str> = include_str!("tx_regression.txt").lines().filter(|l| !l.is_empty()).collect();
    assert!(want == [got.as_str()], "tx_regression mismatch; computed value:\n{got}");
}
