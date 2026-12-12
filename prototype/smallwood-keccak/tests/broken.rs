mod common;
use common::{P, hooked, no_panic, ok, seeded, stmt};
use smallwood_keccak::error::Reject;
use smallwood_keccak::layout::idx;
use smallwood_keccak::params::{ParamSet, Variant};
use smallwood_keccak::field::K;
use smallwood_keccak::prover::{ProverHooks, Tamper, finish_TEST_ONLY, prove_until_q_TEST_ONLY};
use smallwood_keccak::{prove, verify};

const VARIANTS: [Variant; 2] = [Variant::ZFree, Variant::ZCommitted];

/// A proof made with `tamper` (the witness is honest) is rejected by the opening, the LCS check.
fn rejected_with(ps: &ParamSet, tamper: Tamper) {
    let (public, w) = stmt(ps.shape.n, 1);
    let proof = hooked(ps, &public, &w, &ProverHooks { tamper: tamper.clone(), ..Default::default() });
    assert_eq!(no_panic(|| verify(ps, &public, &proof)), Err(Reject::Opening), "{:?} {tamper:?}", ps.variant());
}

#[test]
fn false_y1() {
    for v in VARIANTS {
        let ps = P(v, 1, 12, 512);
        let (public, w) = stmt(1, 1);
        let mut bad = public.clone();
        bad.y1[0][0] ^= 1 << 7;
        let proof = hooked(&ps, &bad, &w, &ProverHooks { skip_check: true, ..Default::default() });
        assert_eq!(no_panic(|| verify(&ps, &bad, &proof)), Err(Reject::Opening), "{v:?}");
        assert!(no_panic(|| verify(&ps, &public, &proof)).is_err(), "{v:?}");
    }
}

#[test]
fn intermediate_state_bit() {
    let ps = P(Variant::ZFree, 1, 12, 512);
    // S_{0,1} starts at bit 1344 of w, S_{0,11} at 1344 + 10 * 1600 (6.3 (a), spec 10 point 2)
    for bit in [1344 + 300, 1344 + 10, 1344 + 16_000 + 5] {
        rejected_with(&ps, Tamper::WitnessBit(bit));
    }
}

#[test]
fn x_and_z_bits() {
    for v in VARIANTS {
        let ps = P(v, 1, 12, 512);
        rejected_with(&ps, Tamper::WitnessBit(0));
        if v == Variant::ZCommitted {
            rejected_with(&ps, Tamper::WitnessBit(ps.shape.b - 1344)); // first bit of z_0
        }
    }
}

#[test]
fn layer_bit() {
    for v in VARIANTS {
        let ps = P(v, 1, 12, 512);
        rejected_with(&ps, Tamper::LayerBit { j: 1, slot: idx(&ps.shape, 5, 0, 0) });
    }
}

#[test]
fn last_instance_public() {
    for v in VARIANTS {
        let ps = P(v, 3, 3, 512);
        let (public, w) = stmt(3, 1);
        let proof = prove(&ps, &public, &w, &mut seeded(1)).unwrap();
        ok(&ps, &public, &proof);
        let mut bad = public.clone();
        bad.y0[2][0] ^= 1;
        assert!(no_panic(|| verify(&ps, &bad, &proof)).is_err(), "{v:?}");
    }
}

/// `prove_until_q` and `finish_TEST_ONLY` (Q-forcing entries): the honest Q gives the bytes of `prove`; any other Q or a false statement is
/// rejected by the opening.
#[test]
fn q_forcing_entries() {
    for v in VARIANTS {
        let ps = P(v, 1, 12, 512);
        let (public, w) = stmt(1, 1);
        let c = prove_until_q_TEST_ONLY(&ps, &public, &w, &mut seeded(1), false);
        let (bytes, e) = finish_TEST_ONLY(&c, &c.q());
        assert_eq!(e.len(), ps.s_prime, "{v:?}");
        // same randomness consumption as `prove`, so the bytes are equal
        assert_eq!(bytes, prove(&ps, &public, &w, &mut seeded(1)).unwrap(), "{v:?}");
        assert_eq!(no_panic(|| verify(&ps, &public, &bytes)), Ok(()), "{v:?}");

        let mut q = c.q();
        q[0] = q[0] + K::ONE;
        let (bad, e) = finish_TEST_ONLY(&c, &q);
        assert_eq!(e.len(), ps.s_prime, "{v:?}");
        assert_eq!(no_panic(|| verify(&ps, &public, &bad)), Err(Reject::Opening), "{v:?} perturbed Q");

        let mut false_pub = public.clone();
        false_pub.y1[0][0] ^= 1 << 7;
        let c = prove_until_q_TEST_ONLY(&ps, &false_pub, &w, &mut seeded(1), true);
        let (bad, e) = finish_TEST_ONLY(&c, &c.q());
        assert_eq!(e.len(), ps.s_prime, "{v:?}");
        assert_eq!(no_panic(|| verify(&ps, &false_pub, &bad)), Err(Reject::Opening), "{v:?} false y1");
    }
}
