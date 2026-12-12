//! Pins the Fiat-Shamir order of spec 4.2: every absorbed item of the proof changes exactly the
//! challenges derived after it, and every public word and INIT parameter changes all of them.
use p3_field::PrimeCharacteristicRing;
use rand::SeedableRng;
use rand::rngs::StdRng;
use sidecar::testgen::random_tx;
use sidecar::tx::Public;
use smallwood::field::F;
use smallwood::transcript::{Transcript, label};
use smallwood::verifier::challenge_digests;
use smallwood::{Lambda, Params, prove};

/// The challenges of spec 4.2 in order: GAMMA, ZC, SC_R x 14, LIN_R, LCS_GAMMA, OPEN.
fn order() -> Vec<u8> {
    let mut v = vec![label::GAMMA, label::ZC];
    v.extend([label::SC_R; 14]);
    v.extend([label::LIN_R, label::LCS_GAMMA, label::OPEN]);
    v
}

fn digests(p: &Params, public: &Public, proof: &[u8]) -> Vec<Vec<u8>> {
    let d = challenge_digests(p, public, proof).expect("replay");
    assert_eq!(d.iter().map(|x| x.0).collect::<Vec<_>>(), order());
    d.into_iter().map(|x| x.1).collect()
}

/// `first_after`: the index of the first challenge derived after the item; flipping a byte of the
/// item must leave challenges before it unchanged and change every one from there on.
fn flip_check(p: &Params, public: &Public, proof: &[u8], base: &[Vec<u8>], at: usize, first_after: usize, what: &str) {
    let mut q = proof.to_vec();
    q[at] ^= 1;
    let d = digests(p, public, &q);
    for (i, (a, b)) in base.iter().zip(&d).enumerate() {
        assert_eq!(a != b, i >= first_after, "{what}: byte {at}, challenge {i} ({:?})", p.lambda);
    }
}

fn check_order(l: Lambda, s: usize) {
    let p = Params::new(l, 4096, s).unwrap();
    let (public, w) = random_tx(&mut StdRng::seed_from_u64(1));
    let proof = prove(&p, &public, &w, &mut StdRng::seed_from_u64(2)).unwrap();
    let base = digests(&p, &public, &proof);
    let (dl, kb) = (l.digest_len(), 4 * l.eta());
    // challenge indices: 0 GAMMA, 1 ZC, 2 + i SC_R of round i (0-based), 16 LIN_R, 17 LCS_GAMMA, 18 OPEN
    flip_check(&p, &public, &proof, &base, 0, 0, "root first byte");
    flip_check(&p, &public, &proof, &base, dl - 1, 0, "root last byte");
    flip_check(&p, &public, &proof, &base, dl, 1, "h_R first byte");
    flip_check(&p, &public, &proof, &base, 2 * dl - 1, 1, "h_R last byte");
    let k = |idx: usize| 2 * dl + kb * idx; // byte offset of the idx-th K element after h_R
    for i in 0..14 {
        for j in 0..4 {
            flip_check(&p, &public, &proof, &base, k(4 * i + j), 2 + i, &format!("round {i} element {j}"));
        }
    }
    for c in 0..6 {
        flip_check(&p, &public, &proof, &base, k(56 + c), 16, &format!("claim {c}"));
    }
    for c in 0..3 {
        flip_check(&p, &public, &proof, &base, k(62 + c), 16, &format!("q' {c}"));
    }
    flip_check(&p, &public, &proof, &base, k(65), 17, "v");
    flip_check(&p, &public, &proof, &base, k(66), 18, "Q first coefficient");
    flip_check(&p, &public, &proof, &base, k(66) + kb * (2 * p.s + p.s_prime) - 1, 18, "Q last byte");
    // every public word changes every challenge
    for i in 0..52 {
        let q = changed(&public, i);
        let d = digests(&p, &q, &proof);
        assert!(base.iter().zip(&d).all(|(a, b)| a != b), "public word {i} ({l:?})");
    }
}

fn changed(public: &Public, i: usize) -> Public {
    let mut q = public.clone();
    let one = F::ONE;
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
fn order_l128() {
    check_order(Lambda::L128, 61);
}

#[test]
fn order_l100() {
    check_order(Lambda::L100, 70);
}

#[test]
fn init_depends_on_each_of_the_eleven_parameters() {
    let words = [128u32, 5, 4096, 61, 26, 24, 14_750, 14, 66, 248, 58];
    let pubw: Vec<F> = (0..52).map(F::from_u32).collect();
    let base = Transcript::init_words_for_tests(Lambda::L128, &words, &pubw);
    // the order and values of init_raw are those of the array (the INIT vector in kat.txt pins them against Python)
    let p = Params::new(Lambda::L128, 4096, 61).unwrap();
    assert!(Transcript::init_raw(&p, &pubw, 14_750, 14, 66, 58) == Transcript::init_words_for_tests(Lambda::L128, &[128, 5, 4096, 61, p.s_prime as u32, p.eta_decs as u32, 14_750, 14, 66, p.n as u32, 58], &pubw));
    for i in 0..11 {
        let mut w = words;
        w[i] += 1;
        assert!(Transcript::init_words_for_tests(Lambda::L128, &w, &pubw) != base, "parameter {i}");
    }
    let mut pubw2 = pubw.clone();
    pubw2[51] += F::ONE;
    assert!(Transcript::init_words_for_tests(Lambda::L128, &words, &pubw2) != base);
}
