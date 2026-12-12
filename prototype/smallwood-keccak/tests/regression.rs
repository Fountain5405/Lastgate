mod common;
use common::{P, c2, hex};
use rand::SeedableRng;
use rand::rngs::StdRng;
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update};
use smallwood_keccak::layout::random_statement;
use smallwood_keccak::params::Variant;
use smallwood_keccak::prove;
use std::io::Read;

/// Frozen proofs (C.7): `name length hex(first 32 bytes of SHAKE256(proof))`; a change of any byte of the
/// protocol, the transcript or the proof format shows up here.
#[test]
fn frozen_proofs() {
    let mut got = Vec::new();
    for (vname, v) in [("zfree", Variant::ZFree), ("zcommitted", Variant::ZCommitted)] {
        for (sname, n) in [("c2", 1), ("n2", 2)] {
            let (public, w) = if n == 1 { c2() } else { random_statement(2, &mut StdRng::seed_from_u64(7)) };
            let ps = P(v, n, 12, 2048);
            let proof = prove(&ps, &public, &w, &mut StdRng::seed_from_u64(1)).unwrap();
            let mut h = [0u8; 32];
            let mut x = Shake256::default();
            x.update(&proof);
            x.finalize_xof().read_exact(&mut h).unwrap();
            got.push(format!("{vname}_{sname} {} {}", proof.len(), hex(&h)));
        }
    }
    let want: Vec<&str> = include_str!("regression.txt").lines().filter(|l| !l.is_empty()).collect();
    assert!(want == got, "regression mismatch; computed values:\n{}", got.join("\n"));
}
