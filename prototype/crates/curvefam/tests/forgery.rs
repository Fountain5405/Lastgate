use curvefam::{CurveFamily, PedersenTree, Trapdoor, break_sim::forge};
use rand::SeedableRng;
use record::{Family, ProveError, testkit::{honest, scenario, tampered_statements}};
use std::sync::OnceLock;

fn fixture() -> &'static (CurveFamily, Trapdoor) {
    static F: OnceLock<(CurveFamily, Trapdoor)> = OnceLock::new();
    F.get_or_init(|| CurveFamily::setup(4, &mut rand::rngs::StdRng::seed_from_u64(5)))
}

#[test]
fn forged_proof_of_inflation_verifies_under_the_curve_family_alone() {
    let (fam, td) = fixture();
    let sc = scenario::<PedersenTree>(4, 7, [70, 30], [1_000_000, 39], 1);
    let (st, root, paths) = (sc.statement(), sc.root(), sc.paths());
    assert!(matches!(fam.prove(&st, &root, &sc.w, &paths), Err(ProveError::Unsatisfied)));
    let mut rng = rand::rngs::StdRng::seed_from_u64(11);
    let forged = forge(fam, td, &st, &root, &mut rng);
    assert!(fam.verify(&st, &root, &forged));
    let h = honest::<PedersenTree>(4, 7);
    let honest_proof = fam.prove(&h.statement(), &h.root(), &h.w, &h.paths()).expect("honest proves");
    assert_eq!(forged.len(), honest_proof.len());
}

#[test]
fn forged_proof_is_bound_to_its_statement() {
    let (fam, td) = fixture();
    let sc = scenario::<PedersenTree>(4, 7, [70, 30], [1_000_000, 39], 1);
    let (st, root) = (sc.statement(), sc.root());
    let forged = forge(fam, td, &st, &root, &mut rand::rngs::StdRng::seed_from_u64(12));
    assert!(fam.verify(&st, &root, &forged));
    for (name, t) in tampered_statements(&st) {
        assert!(!fam.verify(&t, &root, &forged), "{name} verified");
    }
    let other_root = honest::<PedersenTree>(4, 8).root();
    assert_ne!(other_root, root);
    assert!(!fam.verify(&st, &other_root, &forged), "verified under a different root");
}
