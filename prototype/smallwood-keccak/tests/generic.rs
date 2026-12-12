//! Task 3: the generic protocol modules at K (D3b spec 2.5, 3.9, ruling R2).
mod common;
mod d3b;
use common::{Rng, honest_run, mle, stmt};
use d3b::{ks, synthetic_parts};
use smallwood_keccak::field::{K, eq_table};
use smallwood_keccak::layout::{PublicParts, Side, b_in, b_out, idx, parts_slots, parts_tilde};
use smallwood_keccak::merge::{MergeClaim, a_table, a_table_claims, a_tilde, a_tilde_claims, d3a_claims};
use smallwood_keccak::params::{Shape, Variant};
use smallwood_keccak::sumcheck::Form;

const VARIANTS: [Variant; 2] = [Variant::ZFree, Variant::ZCommitted];

#[test]
fn parts_d3a_equal() {
    for v in VARIANTS {
        for (n, phi) in [(3, 3), (1, 12), (2, 1)] {
            let sh = Shape::new(v, n, phi);
            let (public, _) = stmt(n, 5 + n as u64);
            let parts = PublicParts::d3a(&public);
            let (si, so) = (parts_slots(&sh, &parts, Side::In), parts_slots(&sh, &parts, Side::Out));
            assert_eq!((si.clone(), so.clone()), (b_in(&sh, &public), b_out(&sh, &public)), "{v:?} ({n}, {phi})");
            // independent: the public bits sit at g = 0 (In) and g = phi - 1 (Out)
            for k in 0..n {
                for x in 0..256 {
                    let bit = |l: &[u64; 4]| l[x / 64] >> (x % 64) & 1 == 1;
                    assert_eq!(si[idx(&sh, x, 0, k)], bit(&public.y0[k]));
                    assert_eq!(so[idx(&sh, x, phi - 1, k)], bit(&public.y1[k]));
                }
            }
        }
    }
}

#[test]
fn parts_general_c4() {
    let mut rng = Rng(41);
    for v in VARIANTS {
        let sh = Shape::new(v, 5, 3);
        let parts = synthetic_parts(&mut rng, 5, &[1, 4]);
        for side in [Side::In, Side::Out] {
            let slots = parts_slots(&sh, &parts, side);
            for _ in 0..100 {
                let rho = ks(&mut rng, sh.l_slots() as usize);
                assert_eq!(parts_tilde(&sh, &parts, side, &rho), mle(&slots, &rho), "{v:?} {side:?}");
            }
        }
        // a committed destination (None) leaves no output bits at g = phi - 1 for that instance
        let out = parts_slots(&sh, &parts, Side::Out);
        assert!((0..256).all(|x| !out[idx(&sh, x, 2, 0)] && !out[idx(&sh, x, 2, 2)]));
    }
}

#[test]
fn merge_claims_match_d3a() {
    let mut rng = Rng(42);
    for (v, n, phi, seed) in [(Variant::ZFree, 3, 3, 1), (Variant::ZCommitted, 1, 12, 2)] {
        let run = honest_run(v, n, phi, seed);
        let claims = d3a_claims(&run.sh, &run.maps, &PublicParts::d3a(&run.public), &run.lay);
        let g = [rng.k(), rng.k()];
        assert_eq!(a_table_claims(run.sh.l_w, &g, &claims), a_table(&run.sh, &run.maps, g, &run.pts), "{v:?}");
        for _ in 0..20 {
            let rho_w = ks(&mut rng, run.sh.l_w as usize);
            assert_eq!(a_tilde_claims(&g, &claims, &rho_w), a_tilde(&run.sh, &run.maps, g, &run.pts, &rho_w), "{v:?}");
        }
    }
}

#[test]
fn merge_five_claims_c4() {
    let mut rng = Rng(43);
    let l_w = 16usize;
    let pairs: Vec<Vec<(usize, usize)>> = (0..5)
        .map(|c| {
            let rows = if c < 2 { 1 << 14 } else { 1 << 15 };
            let mut p: Vec<(usize, usize)> = (0..40).map(|_| (rng.u64() as usize % rows, rng.u64() as usize % (1 << l_w))).collect();
            p.push((p[0].0, rng.u64() as usize % (1 << l_w))); // one slot carrying two pairs
            p
        })
        .collect();
    let points: Vec<Vec<K>> = (0..5).map(|c| ks(&mut rng, if c < 2 { 14 } else { 15 })).collect();
    let weights = ks(&mut rng, 5);
    let claim = |c: usize, w: K| MergeClaim { weight: w, point: &points[c], low_bits: if c < 2 { 11 } else { 15 }, pairs: &pairs[c], value: Form::default() };
    let claims: Vec<MergeClaim> = (0..5).map(|c| claim(c, weights[c])).collect();
    let gammas = ks(&mut rng, 6);
    let a = a_table_claims(l_w as u32, &gammas[..5], &claims);
    // brute force: eq(point, p) is the full eq table of the point
    let mut brute = vec![K::ZERO; 1 << l_w];
    for c in 0..5 {
        let e = eq_table(&points[c]);
        for &(p, y) in &pairs[c] {
            brute[y] = brute[y] + gammas[c] * weights[c] * e[p];
        }
    }
    assert_eq!(a, brute);
    let mut with_zero = claims.clone();
    with_zero.push(claim(0, K::ZERO));
    assert_eq!(a_table_claims(l_w as u32, &gammas, &with_zero), a);
    for _ in 0..100 {
        let rho_w = ks(&mut rng, l_w);
        let e = eq_table(&rho_w);
        let want = a.iter().zip(&e).fold(K::ZERO, |s, (&x, &y)| s + x * y);
        assert_eq!(a_tilde_claims(&gammas[..5], &claims, &rho_w), want);
        assert_eq!(a_tilde_claims(&gammas, &with_zero, &rho_w), want);
    }
}
