use p3_field::PrimeCharacteristicRing;
use rand::SeedableRng;
use rand::rngs::StdRng;
use sidecar::testgen::random_tx;
use sidecar::tx::{Public, Witness};
use smallwood::verifier::verify_custom_params_for_tests;
use smallwood::{Lambda, ProveError, Params, Reject, inspect, prove, verify};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn tx(seed: u64) -> (Public, Witness) {
    random_tx(&mut StdRng::seed_from_u64(seed))
}

fn make(p: &Params, seed: u64) -> (Public, Vec<u8>) {
    let (public, w) = tx(1);
    let proof = prove(p, &public, &w, &mut StdRng::seed_from_u64(seed)).expect("valid witness");
    (public, proof)
}

fn no_panic(p: &Params, public: &Public, proof: &[u8]) -> Result<(), Reject> {
    catch_unwind(AssertUnwindSafe(|| verify(p, public, proof))).expect("verifier panicked")
}

fn no_panic_custom(p: &Params, public: &Public, proof: &[u8]) -> Result<(), Reject> {
    catch_unwind(AssertUnwindSafe(|| verify_custom_params_for_tests(p, public, proof))).expect("verifier panicked")
}

fn roundtrip(p: Params) {
    let (public, proof) = make(&p, 7);
    let info = inspect(&p, &public, &proof).expect("inspect");
    eprintln!("{:?} N={} s={}: {} bytes, a_mt {}", p.lambda, p.n_leaves(), p.s, proof.len(), info.a_mt);
    assert_eq!(proof.len(), p.proof_len(info.a_mt));
    assert!(proof.len() <= p.proof_len(p.a_mt_worst()));
    assert_eq!(info.leaf_set.len(), p.s_prime);
    assert_eq!(verify(&p, &public, &proof), Ok(()));
}


#[test]
fn l128_4096() {
    roundtrip(Params::best(Lambda::L128, 4096));
}

#[test]
fn l100_4096() {
    roundtrip(Params::best(Lambda::L100, 4096));
}

#[test]
fn l128_1024() {
    roundtrip(Params::best(Lambda::L128, 1024));
}

#[test]
fn invalid_witness() {
    let p = Params::best(Lambda::L128, 4096);
    let (public, mut w) = tx(1);
    w.inputs[0].v += 1;
    let r = prove(&p, &public, &w, &mut StdRng::seed_from_u64(1));
    assert!(matches!(r, Err(ProveError::InvalidWitness(_))), "{r:?}");
}

#[test]
fn bad_params() {
    let (public, w) = tx(1);
    let p = Params::custom(Lambda::L128, 4096, 61, 25, 24, 15_000).unwrap();
    let r = prove(&p, &public, &w, &mut StdRng::seed_from_u64(1));
    assert!(matches!(r, Err(ProveError::BadParams)), "{r:?}");
}

#[test]
fn equal_markers() {
    let p = Params::best(Lambda::L128, 4096);
    let (mut public, proof) = make(&p, 1);
    public.nf[1] = public.nf[0];
    assert_eq!(no_panic(&p, &public, &proof), Err(Reject::EqualMarkers));
    assert_eq!(no_panic(&p, &public, &[]), Err(Reject::EqualMarkers));
}

fn changed(public: &Public, i: usize) -> Public {
    let mut q = public.clone();
    let one = smallwood::field::F::ONE;
    match i {
        0..8 => q.root[i] += one,
        8..16 => q.nf[0][i - 8] += one,
        16..24 => q.nf[1][i - 16] += one,
        24..32 => q.out_rec[0][i - 24] += one,
        32..40 => q.out_rec[1][i - 32] += one,
        40..44 => q.fee ^= 1 << (16 * (i - 40)),
        _ => q.msg[i - 44] += one,
    }
    assert_ne!(q.to_values()[i], public.to_values()[i]);
    q
}

#[test]
fn every_public_word() {
    for l in [Lambda::L128, Lambda::L100] {
        let p = Params::best(l, 4096);
        let (public, proof) = make(&p, 3);
        assert_eq!(no_panic(&p, &public, &proof), Ok(()));
        let mut skipped = 0;
        for i in 0..52 {
            let q = changed(&public, i);
            if q.nf[0] == q.nf[1] {
                skipped += 1;
                continue;
            }
            assert!(no_panic(&p, &q, &proof).is_err(), "public word {i} accepted ({l:?})");
        }
        assert_eq!(skipped, 0, "no single-word change makes the markers equal for this transaction ({l:?})");
    }
}

#[test]
fn forced_parameter_sets() {
    let c = Params::custom(Lambda::L128, 4096, 61, 25, 24, 15_080).unwrap();
    let r = Params::new(Lambda::L128, 4096, 61).unwrap();
    let (public, w) = tx(1);
    let pc = prove(&c, &public, &w, &mut StdRng::seed_from_u64(5)).unwrap();
    let pr = prove(&r, &public, &w, &mut StdRng::seed_from_u64(5)).unwrap();
    assert_eq!(no_panic(&c, &public, &pc), Err(Reject::Params));
    assert_eq!(no_panic(&c, &public, &pr), Err(Reject::Params));
    assert_eq!(no_panic(&c, &public, &[]), Err(Reject::Params));
    // `inspect` has the same parameter gate as `verify`
    assert!(inspect(&c, &public, &pc).is_none());
    assert!(inspect(&r, &public, &pr).is_some());
    assert_eq!(no_panic_custom(&c, &public, &pc), Ok(()));
    assert!(no_panic(&r, &public, &pc).is_err());
    assert!(no_panic_custom(&r, &public, &pc).is_err());
    assert!(no_panic_custom(&c, &public, &pr).is_err());
    assert_eq!(no_panic(&r, &public, &pr), Ok(()));
    // other (lambda, N, s)
    assert!(no_panic(&Params::new(Lambda::L128, 4096, 60).unwrap(), &public, &pr).is_err());
    assert!(no_panic(&Params::new(Lambda::L128, 8192, 61).unwrap(), &public, &pr).is_err());
    // a K4 proof under L128
    let r100 = Params::new(Lambda::L100, 4096, 70).unwrap();
    let p100 = prove(&r100, &public, &w, &mut StdRng::seed_from_u64(5)).unwrap();
    assert_eq!(no_panic(&r100, &public, &p100), Ok(()));
    assert!(no_panic(&r, &public, &p100).is_err());
}

/// Shows only that the proof depends on the prover's generator: two seeds give proofs that share
/// almost no 4-byte word of the fixed part. It says nothing about masking or zero knowledge (the
/// roots differ with different tapes even if no mask were drawn).
#[test]
fn prover_uses_its_generator() {
    for l in [Lambda::L128, Lambda::L100] {
        let p = Params::best(l, 4096);
        let ((_, proof), (_, proof2)) = (make(&p, 7), make(&p, 8));
        let (a, b) = (&proof[..p.fixed_len()], &proof2[..p.fixed_len()]);
        let eq = a.chunks_exact(4).zip(b.chunks_exact(4)).filter(|(x, y)| x == y).count();
        assert!(eq * 100 < a.len() / 4, "{eq} equal words");
    }
}
