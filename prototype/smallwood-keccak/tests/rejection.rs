//! Spec 8.4: the rejection rate of the hiding predicate at round 7 (not a forgery test).
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use smallwood_keccak::field::K;
use smallwood_keccak::merge::tail_accepts;

fn random_k(rng: &mut StdRng) -> K {
    let mut b = [0u8; 16];
    rng.fill_bytes(&mut b);
    K(u128::from_le_bytes(b))
}

/// An accepted prefix r_1..r_6, each drawn until the predicate accepts it.
fn prefix(rng: &mut StdRng) -> Vec<K> {
    let mut r = Vec::new();
    while r.len() < 6 {
        let c = random_k(rng);
        if tail_accepts(&r, c) {
            r.push(c);
        }
    }
    r
}

#[test]
fn rate_at_round_7() {
    let mut rng = StdRng::seed_from_u64(84);
    let rejected = (0..10_000).filter(|_| {
        let p = prefix(&mut rng);
        !tail_accepts(&p, random_k(&mut rng))
    });
    let count = rejected.count();
    eprintln!("{count} of 10000 rejected");
    assert!((6_910..=7_329).contains(&count), "{count}");
}

#[test]
#[ignore = "lab: 100 prefixes x 1,000 candidates, per-prefix rates printed for spec 6.2"]
fn per_prefix_rates() {
    let mut rng = StdRng::seed_from_u64(84);
    let mut total = 0;
    for i in 0..100 {
        let p = prefix(&mut rng);
        let n = (0..1000).filter(|_| !tail_accepts(&p, random_k(&mut rng))).count();
        println!("prefix {i}: {n} / 1000 rejected");
        total += n;
    }
    // spec 8.4: paper interval 0.70915-0.71477 x 100,000 = 70,915..71,477, widened by 4 sd (sd = sqrt(1e5 x 0.71196 x 0.28804) = 143.2), rounded outward
    assert!((70_342..=72_050).contains(&total), "{total}");
}
