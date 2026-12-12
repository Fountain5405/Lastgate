use rand::SeedableRng;
use rand::rngs::StdRng;
use sidecar::testgen::random_tx;
use sidecar::tx::Public;
use smallwood::{Lambda, Params, Reject, prove, verify};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn setup(l: Lambda) -> (Params, Public, Vec<u8>) {
    let p = Params::best(l, 4096);
    let (public, w) = random_tx(&mut StdRng::seed_from_u64(1));
    let proof = prove(&p, &public, &w, &mut StdRng::seed_from_u64(2)).unwrap();
    (p, public, proof)
}

fn check(p: &Params, public: &Public, proof: &[u8]) -> Result<(), Reject> {
    catch_unwind(AssertUnwindSafe(|| verify(p, public, proof))).expect("verifier panicked")
}

#[test]
fn truncated_and_extended() {
    let (p, public, proof) = setup(Lambda::L128);
    let n = proof.len();
    let mut lens: Vec<usize> = (0..200).map(|i| i * n / 200).collect();
    lens.extend([0, 1, p.fixed_len() - 1, p.fixed_len(), p.fixed_len() + 1, n - 1]);
    for len in lens {
        assert!(check(&p, &public, &proof[..len]).is_err(), "prefix {len} accepted");
    }
    assert!(check(&p, &public, &[]).is_err());
    let mut longer = proof.clone();
    longer.push(0);
    assert!(check(&p, &public, &longer).is_err());
}

#[test]
fn noncanonical_word() {
    for l in [Lambda::L128, Lambda::L100] {
        let (p, public, proof) = setup(l);
        // F words span 2D .. fixed_len - s' * T
        let start = 2 * l.digest_len();
        let words = (p.fixed_len() - p.s_prime * l.tape_len() - start) / 4;
        for i in 0..50 {
            let at = start + 4 * (i * words / 50);
            let mut bad = proof.clone();
            bad[at..at + 4].copy_from_slice(&2_130_706_433u32.to_le_bytes());
            assert_eq!(check(&p, &public, &bad), Err(Reject::Encoding), "word at {at} ({l:?})");
        }
    }
}

fn flip_all(l: Lambda, step: usize) -> usize {
    let (p, public, proof) = setup(l);
    assert_eq!(check(&p, &public, &proof), Ok(()));
    let mut count = 0;
    for at in (0..proof.len()).step_by(step) {
        for x in [0x01u8, 0x80] {
            let mut bad = proof.clone();
            bad[at] ^= x;
            assert!(check(&p, &public, &bad).is_err(), "byte {at} ^ {x:#x} accepted ({l:?})");
            count += 1;
        }
    }
    count
}

#[test]
fn every_97th_byte() {
    for l in [Lambda::L128, Lambda::L100] {
        eprintln!("{l:?}: {} alterations rejected", flip_all(l, 97));
    }
}

#[test]
#[ignore = "lab"]
fn every_byte() {
    for l in [Lambda::L128, Lambda::L100] {
        eprintln!("{l:?}: {} alterations rejected, 0 accepted", flip_all(l, 1));
    }
}
