//! Spec 8.4: the rejection rate of the hiding predicate at round 8 (not a forgery test).
mod common;
mod d3b;
use common::Rng;
use d3b::rk256;
use smallwood_keccak::field::K256;
use smallwood_keccak::merge::tail_accepts;

/// An accepted prefix r_1..r_7, each drawn until the predicate accepts it.
fn prefix(rng: &mut Rng) -> Vec<K256> {
    let mut r = Vec::new();
    while r.len() < 7 {
        let c = rk256(rng);
        if tail_accepts(&r, c) {
            r.push(c);
        }
    }
    r
}

#[test]
fn rate_at_round_8() {
    let mut rng = Rng(84);
    let count = (0..10_000)
        .filter(|_| {
            let p = prefix(&mut rng);
            !tail_accepts(&p, rk256(&mut rng))
        })
        .count();
    eprintln!("{count} of 10000 rejected");
    assert!((6_918..=7_318).contains(&count), "{count}");
}

#[test]
#[ignore = "lab: 100 prefixes x 1,000 candidates, per-prefix rates printed"]
fn per_prefix_rates_256() {
    let mut rng = Rng(84);
    let mut total = 0;
    for i in 0..100 {
        let p = prefix(&mut rng);
        let n = (0..1000).filter(|_| !tail_accepts(&p, rk256(&mut rng))).count();
        println!("prefix {i}: {n} / 1000 rejected");
        total += n;
    }
    assert!((70_425..=71_933).contains(&total), "{total}");
}
