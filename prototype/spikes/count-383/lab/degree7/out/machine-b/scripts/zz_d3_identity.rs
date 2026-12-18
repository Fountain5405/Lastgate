//! Job-local check (not part of the patch): hashes of d = 3 proofs of the D1 statement for fixed seeds.
use rand::SeedableRng;
use rand::rngs::StdRng;
use sha3::{Digest, Sha3_256};
use sidecar::testgen::random_tx;
use smallwood::{Lambda, Params, prove};

#[test]
fn dump_d3_proof_hashes() {
    let sets = [
        Params::best(Lambda::L128, 4096),
        Params::best(Lambda::L100, 4096),
        Params::best(Lambda::L128, 1024),
        Params::best(Lambda::L128, 65536),
        Params::new(Lambda::L128, 4096, 61).unwrap(),
    ];
    for p in &sets {
        for seed in 1..=3u64 {
            let (public, w) = random_tx(&mut StdRng::seed_from_u64(seed));
            let proof = prove(p, &public, &w, &mut StdRng::seed_from_u64(seed + 100)).unwrap();
            let hx: String = Sha3_256::digest(&proof).iter().map(|b| format!("{b:02x}")).collect();
            println!("IDENT {:?} N={} s={} seed={} len={} sha3_256={hx}", p.lambda, p.n_leaves(), p.s, seed, proof.len());
        }
    }
}
