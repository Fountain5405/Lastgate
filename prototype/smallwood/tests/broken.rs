//! A broken statement cannot be proven (review I5): the honest prover procedure is run with the
//! statement check skipped, and the public `verify` must reject with `Reject::Opening`.
use p3_field::PrimeCharacteristicRing;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use sidecar::hash::Digest;
use sidecar::testgen::random_tx;
use sidecar::tx::{Public, Witness};
use smallwood::encoding::{build_w, encoding};
use smallwood::field::F;
use smallwood::prover::{prove_unchecked_for_tests, prove_w_for_tests};
use smallwood::{Lambda, Params, Reject, verify};

fn params() -> Params {
    Params::new(Lambda::L128, 4096, 61).unwrap()
}

fn rand_digest(r: &mut StdRng) -> Digest {
    core::array::from_fn(|_| F::from_u32(r.next_u32() % 1_000_000))
}

fn reject(public: &Public, witness: &Witness, what: &str) {
    let p = params();
    let proof = prove_unchecked_for_tests(&p, public, witness, &mut StdRng::seed_from_u64(77));
    assert_eq!(verify(&p, public, &proof), Err(Reject::Opening), "{what}");
}

#[test]
fn control_valid_statement_verifies() {
    let p = params();
    let (public, w) = random_tx(&mut StdRng::seed_from_u64(1));
    let proof = prove_unchecked_for_tests(&p, &public, &w, &mut StdRng::seed_from_u64(77));
    assert_eq!(verify(&p, &public, &proof), Ok(()));
    let proof = prove_w_for_tests(&p, &public, &build_w(&public, &w), &mut StdRng::seed_from_u64(77));
    assert_eq!(verify(&p, &public, &proof), Ok(()));
}

#[test]
fn broken_statements_are_rejected() {
    let mut r = StdRng::seed_from_u64(2);
    let (public, mut w) = random_tx(&mut r);
    w.inputs[0].path[3] = rand_digest(&mut r);
    reject(&public, &w, "wrong path");

    let (mut public, w) = random_tx(&mut r);
    public.nf[1] = rand_digest(&mut r);
    reject(&public, &w, "wrong marker");

    let (mut public, w) = random_tx(&mut r);
    public.out_rec[1][2] += F::ONE;
    reject(&public, &w, "wrong output record");

    let (public, mut w) = random_tx(&mut r);
    w.inputs[0].v += 1;
    reject(&public, &w, "altered amount");

    let (mut public, w) = random_tx(&mut r);
    assert!(public.fee < u64::MAX);
    public.fee += 1;
    reject(&public, &w, "unbalanced");
}

/// Recompute every S-box output as the cube of its input form, in increasing row order.
fn refill(w: &mut [F]) {
    let e = encoding();
    for x in 0..13_320 {
        let v = e.a_s[x].eval(w);
        w[1430 + x] = v * v * v;
    }
}

/// Like `build_w` from the free entries on: also recomputes every swap difference d = bit * (sib - cur).
fn refill_all(w: &mut [F]) {
    let e = encoding();
    let m4 = [[2u32, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]];
    for pi in 0..90 {
        if pi < 84 && (6..38).contains(&(pi % 42)) {
            let (i, k) = (pi / 42, pi % 42 - 6);
            let ib = 632 * i;
            for j in 0..8 {
                let cur = (0..16).fold(F::ZERO, |a, c| {
                    let m = m4[j % 4][c % 4] * if j / 4 == c / 4 { 2 } else { 1 };
                    a + F::from_u32(m) * w[1430 + 148 * (pi - 1) + 132 + c]
                });
                w[ib + 376 + 8 * k + j] = w[ib + 88 + k] * (w[ib + 120 + 8 * k + j] - cur);
            }
        }
        for g in 0..148 {
            let v = e.a_s[148 * pi + g].eval(w);
            w[1430 + 148 * pi + g] = v * v * v;
        }
    }
}

#[test]
fn broken_witness_vectors_are_rejected() {
    let p = params();
    let (public, wit) = random_tx(&mut StdRng::seed_from_u64(3));
    let w = build_w(&public, &wit);
    let go = |w2: &[F], what: &str| {
        let proof = prove_w_for_tests(&p, &public, w2, &mut StdRng::seed_from_u64(78));
        assert_eq!(verify(&p, &public, &proof), Err(Reject::Opening), "{what}");
    };
    // an amount bit set to 2, every dependent entry recomputed
    let mut w2 = w.clone();
    w2[24 + 5] = F::from_u32(2);
    refill_all(&mut w2);
    go(&w2, "bit entry 2");
    // an index bit set to 2
    let mut w2 = w.clone();
    w2[88 + 9] = F::from_u32(2);
    refill_all(&mut w2);
    go(&w2, "index bit 2");
    // a carry pair changed with its value c0 + 2 c1 preserved: every balance row still holds
    let mut w2 = w.clone();
    w2[1424] += F::from_u32(2);
    w2[1425] -= F::ONE;
    refill(&mut w2);
    go(&w2, "carry pair");
    // a swap difference at the last level changed
    let mut w2 = w.clone();
    w2[376 + 8 * 31 + 3] += F::ONE;
    refill(&mut w2);
    go(&w2, "swap difference at level 31");
}
