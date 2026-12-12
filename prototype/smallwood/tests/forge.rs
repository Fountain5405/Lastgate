use rand::SeedableRng;
use rand::rngs::StdRng;
use sidecar::testgen::random_tx;
use p3_field::PrimeCharacteristicRing;
use smallwood::field::K5;
use smallwood::forge::Forger;
use smallwood::prover::{Committed, prove_until_q};
use smallwood::verifier::verify_custom_params_for_tests;
use smallwood::{Lambda, Params, Reject, verify};
use sidecar::tx::Public;

fn setup(p: &Params, seed: u64) -> (Public, Committed<K5>) {
    let (mut public, w) = random_tx(&mut StdRng::seed_from_u64(seed));
    assert!(public.fee < u64::MAX);
    public.fee += 1;
    let c = prove_until_q::<K5, _>(p, &public, &w, &mut StdRng::seed_from_u64(seed + 1), true);
    (public, c)
}

fn toy() -> Params {
    Params::custom(Lambda::L128, 1024, 32, 2, 12, 15_080).expect("toy params")
}

/// Returns the number of successes; checks every success and `failures_to_check` failures with the verifier.
fn run(attempts: usize, failures_to_check: usize, seed: u64) -> usize {
    let p = toy();
    let (public, c) = setup(&p, 5);
    let f = Forger::<K5>::new(&c);
    assert!(f.delta() != K5::ZERO);
    let mut rng = StdRng::seed_from_u64(seed);
    let (mut succ, mut fails) = (0, 0);
    for _ in 0..attempts {
        let a = f.attempt(&mut rng);
        if a.success {
            succ += 1;
            assert_eq!(verify_custom_params_for_tests(&p, &public, &a.proof), Ok(()));
            assert_eq!(verify(&p, &public, &a.proof), Err(Reject::Params));
        } else if fails < failures_to_check {
            fails += 1;
            assert_eq!(verify_custom_params_for_tests(&p, &public, &a.proof), Err(Reject::Opening));
            assert_eq!(verify(&p, &public, &a.proof), Err(Reject::Params));
        }
    }
    assert_eq!(fails, failures_to_check);
    succ
}

#[test]
fn quick() {
    let s = run(5_000, 50, 11);
    eprintln!("quick successes: {s}");
    assert!((5..=45).contains(&s), "{s}");
}

#[test]
#[ignore = "lab"]
fn tightness() {
    let s = run(100_000, 200, 12);
    eprintln!("tightness successes: {s}");
    assert!((318..=476).contains(&s), "{s}");
}

#[test]
#[ignore = "lab"]
fn factor_q() {
    let p = toy();
    let (_, c) = setup(&p, 5);
    let f = Forger::<K5>::new(&c);
    let mut rng = StdRng::seed_from_u64(13);
    let hits = (0..5_000).filter(|_| (0..16).any(|_| f.attempt(&mut rng).success)).count();
    eprintln!("factor_q trials with a success: {hits}");
    assert!((241..=376).contains(&hits), "{hits}");
}

#[test]
fn control() {
    let p = Params::new(Lambda::L128, 4096, 61).expect("real params");
    let (public, c) = setup(&p, 6);
    let f = Forger::<K5>::new(&c);
    let mut rng = StdRng::seed_from_u64(14);
    let s = (0..2_000)
        .filter(|_| {
            let a = f.attempt(&mut rng);
            assert_eq!(verify(&p, &public, &a.proof), Err(Reject::Opening));
            a.success
        })
        .count();
    eprintln!("control successes: {s}");
    assert_eq!(s, 0);
}

#[test]
fn free_attempt() {
    let p = toy();
    let (public, c) = setup(&p, 5);
    let mut rng = StdRng::seed_from_u64(15);
    let a = smallwood::forge::attempt(&c, &mut rng);
    assert_eq!(verify_custom_params_for_tests(&p, &public, &a.proof).is_ok(), a.success);
}
