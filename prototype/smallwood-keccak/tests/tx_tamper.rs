//! Tamper tests on the KAT transaction proof (the transaction-mode counterpart of D3a's tests/tamper.rs).
mod common;
mod d3b;
use common::{Rng, no_panic};
use d3b::{chosen, ctr_start256, kat_proof, shard};
use smallwood_keccak::error::Reject;
use smallwood_keccak::field::K256;
use smallwood_keccak::proof::parse_fixed_ext;
use smallwood_keccak::tx_ref::kat_tx;
use smallwood_keccak::{inspect_tx, verify_tx};

fn check(proof: &[u8]) -> Result<(), Reject> {
    let (public, _) = kat_tx();
    no_panic(|| verify_tx(&chosen(), &public, proof))
}

/// Byte offset of item 6 (the counters): items 1 to 5 and 4b come before it.
fn ctr_at(proof: &[u8]) -> usize {
    ctr_start256(&chosen(), proof)
}

/// Byte offsets of the first byte of items 1 to 16 of 5.1.
fn item_starts(proof: &[u8]) -> Vec<usize> {
    let lens = item_lens(proof);
    // item 4b follows item 4 and is not one of the 16 numbered items
    let mut at = 0;
    let mut starts = Vec::new();
    for (i, l) in lens.iter().enumerate() {
        if i != 4 {
            starts.push(at);
        }
        at += l;
    }
    starts
}

/// Byte lengths of items 1, 2, 3, 4, 4b, 5, 6, ..., 16 of 5.1, in order.
fn item_lens(proof: &[u8]) -> [usize; 17] {
    let (p, rest) = parse_fixed_ext::<K256>(&chosen(), proof).unwrap();
    let layers: usize = p.layers.iter().map(|l| l.l1.iter().flatten().count() + l.vals.len() + l.l2.iter().flatten().count()).sum();
    let pc = p.pc.as_ref().map_or(0, |c| c.rounds.iter().flatten().count() + c.vals.len());
    let o = &p.open;
    let lens = [
        32,
        32,
        32,
        32 * layers,
        32 * pc,
        32 * p.merge.rounds.iter().flatten().count(),
        p.merge.ctrs.len(),
        32 * p.rs.s_hat.len(),
        32 * p.rs.rounds.iter().flatten().count(),
        32 * p.lin.q.len(),
        32,
        32 * p.q.len(),
        2 * o.rows_at_e.iter().flatten().count(),
        2 * o.decs.md_at_e.iter().flatten().count(),
        2 * o.decs.r_at_s.iter().flatten().count(),
        16 * o.decs.tapes.len(),
        rest.len(),
    ];
    assert_eq!(lens.iter().sum::<usize>(), proof.len());
    lens
}

#[test]
fn truncated_and_extended_tx() {
    let proof = kat_proof();
    assert_eq!(check(&[]), Err(Reject::Length));
    let mut rng = Rng(15);
    for _ in 0..20 {
        let len = rng.u64() as usize % proof.len();
        assert_eq!(check(&proof[..len]), Err(Reject::Length), "prefix {len}");
    }
    for extra in [1, 32] {
        let longer = [proof, &vec![0; extra][..]].concat();
        assert_eq!(check(&longer), Err(Reject::Length), "+{extra}");
    }
}

#[test]
fn sampled_bytes_tx() {
    let proof = kat_proof();
    assert_eq!(check(proof), Ok(()));
    let mut rng = Rng(16);
    let n = proof.len();
    let mut cases: Vec<(usize, u8)> = (0..64).map(|i| (i * n / 64 + rng.u64() as usize % ((i + 1) * n / 64 - i * n / 64), 0x01)).collect();
    let starts = item_starts(proof);
    assert_eq!(starts.len(), 16);
    // the counter region that counter_bytes_tx targets holds the proof's counters
    let (public, _) = kat_tx();
    let ctrs = inspect_tx(&chosen(), &public, proof).expect("inspect_tx").ctrs;
    assert_eq!(ctrs.len(), chosen().shape.l_star as usize);
    assert_eq!(&proof[ctr_at(proof)..][..ctrs.len()], &ctrs[..]);
    cases.extend(starts.into_iter().map(|s| (s, 0x80)));
    for (at, x) in cases {
        let mut bad = proof.to_vec();
        bad[at] ^= x;
        assert!(check(&bad).is_err(), "byte {at} ^ {x:#x} accepted");
    }
}

#[test]
#[ignore = "lab: every byte of the KAT proof, two flips each; SHARD_INDEX/SHARD_COUNT"]
fn every_byte_tx() {
    let proof = kat_proof();
    assert_eq!(check(proof), Ok(()));
    let (index, count) = shard();
    let (mut rejected, mut total) = (0, 0);
    for at in (0..proof.len()).filter(|p| p % count == index) {
        for x in [0x01u8, 0x80] {
            let mut bad = proof.to_vec();
            bad[at] ^= x;
            total += 1;
            if check(&bad).is_err() {
                rejected += 1;
            } else {
                println!("ACCEPTED byte {at} ^ {x:#x}");
            }
        }
    }
    println!("SHARD every_byte_tx {index}/{count} {rejected} {total}");
    assert_eq!(rejected, total);
}

#[test]
#[ignore = "lab: every counter byte of the KAT proof to its 255 other values"]
fn counter_bytes_tx() {
    let proof = kat_proof();
    assert_eq!(check(proof), Ok(()));
    let (public, _) = kat_tx();
    let ctrs = inspect_tx(&chosen(), &public, proof).expect("inspect_tx").ctrs;
    let at = ctr_at(proof);
    assert_eq!(&proof[at..at + ctrs.len()], &ctrs[..]);
    let (mut rejected, mut total) = (0, 0);
    for k in 0..ctrs.len() {
        for v in (0..=255u8).filter(|&v| v != ctrs[k]) {
            let mut bad = proof.to_vec();
            bad[at + k] = v;
            total += 1;
            if check(&bad).is_err() {
                rejected += 1;
            } else {
                println!("ACCEPTED counter {k} = {v}");
            }
        }
    }
    println!("counter_bytes_tx {rejected} {total}");
    assert_eq!(rejected, total);
}
