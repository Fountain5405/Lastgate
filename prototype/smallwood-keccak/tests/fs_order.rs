//! Pins the Fiat-Shamir order of spec 4.2: flipping a byte of any absorbed item of the proof leaves the
//! challenges before it unchanged and changes every one from there on.
mod common;
use common::{P, ctr_start, seeded, stmt};
use smallwood_keccak::layout::Public;
use smallwood_keccak::params::{ParamSet, Variant};
use smallwood_keccak::prove;
use smallwood_keccak::transcript::label::*;
use smallwood_keccak::verifier::challenge_digests_TEST_ONLY;

/// The challenges of spec 4.2 in order.
fn order(ps: &ParamSet) -> Vec<u8> {
    let sh = &ps.shape;
    let mut v = vec![GAMMA, OUT_PT];
    for _ in 0..sh.d {
        v.extend(vec![L1_R; 11 + sh.l_z as usize]);
        v.push(L2_ALPHA);
        v.extend([L2_R; 11]);
    }
    v.push(MERGE_GAMMA);
    v.extend([MG_R; 4]);
    v.extend(vec![MG_T; sh.l_star as usize]);
    v.push(RS_R2);
    v.extend(vec![RSC_R; sh.l_star as usize]);
    v.extend([LIN_R, LCS_GAMMA, OPEN]);
    v
}

fn digests(ps: &ParamSet, public: &Public, proof: &[u8]) -> Vec<[u8; 32]> {
    let d = challenge_digests_TEST_ONLY(ps, public, proof).expect("replay");
    assert_eq!(d.iter().map(|x| x.0).collect::<Vec<_>>(), order(ps));
    d.into_iter().map(|x| x.1).collect()
}

const CASES: [(Variant, usize, usize, usize); 2] = [(Variant::ZFree, 1, 12, 2048), (Variant::ZCommitted, 3, 3, 512)];

/// The proof, its public values and its challenges (labels checked against `order`).
fn setup(&(v, n, phi, leaves): &(Variant, usize, usize, usize)) -> (ParamSet, Public, Vec<u8>, Vec<[u8; 32]>) {
    let ps = P(v, n, phi, leaves);
    let (public, w) = stmt(n, 1);
    let proof = prove(&ps, &public, &w, &mut seeded(1)).unwrap();
    let base = digests(&ps, &public, &proof);
    (ps, public, proof, base)
}

#[test]
fn order_of_challenges() {
    CASES.iter().for_each(|c| drop(setup(c)));
}

#[test]
fn flip_changes_exactly_later() {
    CASES.iter().for_each(check_flips);
}

fn check_flips(case: &(Variant, usize, usize, usize)) {
    let (ps, public, proof, base) = setup(case);
    let ps = &ps;
    // `first_after`: the index of the first challenge derived after the item at byte `at`.
    let flip = |at: usize, first_after: usize, what: &str| {
        let mut q = proof.clone();
        q[at] ^= 1;
        for (i, (a, b)) in base.iter().zip(&digests(ps, &public, &q)).enumerate() {
            assert_eq!(a != b, i >= first_after, "{what}: byte {at}, challenge {i} ({:?})", ps.variant());
        }
    };
    let sh = &ps.shape;
    let (d, l, ls, lw, m) = (sh.d, 11 + sh.l_z as usize, sh.l_star as usize, sh.l_w as usize, sh.m);
    flip(0, 0, "root first byte");
    flip(31, 0, "root last byte");
    flip(32, 1, "h_R first byte");
    flip(63, 1, "h_R last byte");
    flip(64, 2, "m_out");
    for j in 0..d {
        let (base_idx, at) = (2 + j * (l + 12), 80 + j * 16 * (3 * l + 25));
        for i in [0, l - 1] {
            for e in 0..3 {
                flip(at + 48 * i + 16 * e, base_idx + i, &format!("layer {j} L1 round {i} element {e}"));
            }
        }
        for (e, name) in ["m_O", "m_L", "m_R"].iter().enumerate() {
            flip(at + 48 * l + 16 * e, base_idx + l, &format!("layer {j} {name}"));
        }
        for i in [0, 10] {
            for e in 0..2 {
                flip(at + 48 * l + 48 + 32 * i + 16 * e, base_idx + l + 1 + i, &format!("layer {j} L2 round {i} element {e}"));
            }
        }
    }
    let mg = 2 + d * (l + 12);
    let ctr_at = ctr_start(ps);
    let mg_at = ctr_at - 32 * lw;
    // head rounds i < 4 and tail rounds: the challenge after merge message i is at mg + 1 + i
    for i in [0, 3, 4, lw - 1] {
        for e in 0..2 {
            flip(mg_at + 32 * i + 16 * e, mg + 1 + i, &format!("merge round {i} element {e}"));
        }
    }
    for t in 0..ls {
        flip(ctr_at + t, mg + 5 + t, &format!("counter {t}")); // the counter is part of its own challenge
    }
    let (s_at, rs2) = (ctr_at + ls, mg + 5 + ls);
    for v in [0, 15] {
        flip(s_at + 16 * v, rs2, &format!("s_hat {v}"));
    }
    let rs_at = s_at + 256;
    for i in [0, ls - 1] {
        for e in 0..2 {
            flip(rs_at + 32 * i + 16 * e, rs2 + 1 + i, &format!("RS round {i} element {e}"));
        }
    }
    let (q_at, lin_r) = (rs_at + 32 * ls, rs2 + 1 + ls);
    flip(q_at, lin_r, "q' first");
    flip(q_at + 16 * m - 1, lin_r, "q' last byte");
    flip(q_at + 16 * m, lin_r + 1, "v");
    flip(q_at + 16 * m + 16, lin_r + 2, "Q first coefficient");
    flip(q_at + 16 * m + 16 * (ps.d_q() + 1) - 1, lin_r + 2, "Q last byte");
    assert_eq!(base.len(), lin_r + 3);
}
