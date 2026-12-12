//! A counting check for the real point sets; it is NOT a test of zero knowledge.
//!
//! Spec 7.1 row 9a (item 8a of the proof) says: for fixed witness values W of a row, the map from
//! the s' random values Rnd on Om' to the row polynomial's values on E is a bijection, because Om
//! and the domain are disjoint. This test checks that counting argument on the actual points of
//! both real parameter sets. Nothing here simulates a proof or measures leakage; no test in this
//! crate establishes zero knowledge, which rests on the arguments of spec section 7.
use p3_field::PrimeCharacteristicRing;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use smallwood::field::{F, coset_point, dom_point, rand_f};
use smallwood::poly::{eval, interpolate};
use smallwood::{Lambda, Params};

fn check(p: &Params, seed: u64) {
    let (s, sp) = (p.s, p.s_prime);
    let mut rng = StdRng::seed_from_u64(seed);
    let om: Vec<F> = (0..s).map(coset_point).collect();
    let om2: Vec<F> = (s..s + sp).map(coset_point).collect();
    for round in 0..5 {
        // a random row of s witness values, a random set E of s' distinct domain points, arbitrary targets
        let w: Vec<F> = (0..s).map(|_| rand_f(&mut rng)).collect();
        let mut idx = std::collections::BTreeSet::new();
        while idx.len() < sp {
            idx.insert(rng.next_u32() as usize % p.n_leaves());
        }
        let e: Vec<F> = idx.iter().map(|&j| dom_point(p.log_n, j)).collect();
        let targets: Vec<F> = (0..sp).map(|_| rand_f(&mut rng)).collect();
        // Om, Om' and E are pairwise disjoint (interpolate would panic on a repeated point)
        // the unique polynomial of degree < s + s' through (Om, w) and (E, targets) ...
        let xs: Vec<F> = om.iter().chain(&e).copied().collect();
        let ys: Vec<F> = w.iter().chain(&targets).copied().collect();
        let through_e = interpolate(&xs, &ys);
        // ... fixes the only possible random values on Om'
        let r: Vec<F> = om2.iter().map(|&x| eval(&through_e, x)).collect();
        // rebuild the row polynomial the way the prover does, through Om and Om'
        let xs2: Vec<F> = om.iter().chain(&om2).copied().collect();
        let ys2: Vec<F> = w.iter().chain(&r).copied().collect();
        let row = interpolate(&xs2, &ys2);
        assert_eq!(row.len(), s + sp);
        for (x, t) in e.iter().zip(&targets) {
            assert_eq!(eval(&row, *x), *t, "round {round}: targets hit");
        }
        // and no other choice does: change one random value and a target is missed
        let k = round % sp;
        let mut r2 = r.clone();
        r2[k] += F::ONE;
        let ys3: Vec<F> = w.iter().chain(&r2).copied().collect();
        let row2 = interpolate(&xs2, &ys3);
        assert!(e.iter().zip(&targets).any(|(x, t)| eval(&row2, *x) != *t), "round {round}: uniqueness");
    }
}

#[test]
fn counting_argument_on_the_real_point_sets() {
    check(&Params::new(Lambda::L128, 4096, 61).unwrap(), 1);
    check(&Params::new(Lambda::L100, 4096, 70).unwrap(), 2);
}
