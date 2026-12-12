use rand::SeedableRng;

#[test]
fn curve_family_suite() {
    let mut rng = rand::rngs::StdRng::seed_from_u64(1);
    let (fam, _td) = curvefam::CurveFamily::setup(4, &mut rng);
    record::testkit::run_family_suite(&fam, 4);
}

#[test]
fn breakdown_figures_are_in_range() {
    let b = curvefam::count_constraints(4);
    assert!(
        b.sha256_per_block > 10_000
            && b.blake2s_per_block > 5_000
            && b.pedersen_per_level > 500
            && b.total > 14 * b.sha256_per_block
    );
}

#[test]
fn false_cases_are_rejected_by_the_constraint_system() {
    use record::testkit::{false_cases, honest};
    use curvefam::{CurveFamily, PedersenTree};
    let sc = honest::<PedersenTree>(4, 1);
    let ok = CurveFamily::unsatisfied_constraint(4, &sc.statement(), &sc.root(), &sc.w, &sc.paths());
    assert_eq!(ok, Ok(None), "honest");
    for (name, sc, st) in false_cases::<PedersenTree>(4, 1) {
        let r = CurveFamily::unsatisfied_constraint(4, &st, &sc.root(), &sc.w, &sc.paths());
        let Ok(Some(c)) = r else { panic!("{name}: not rejected by the constraint system: {r:?}") };
        println!("{name}: {c}");
    }
}
