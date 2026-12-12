use hashfam::{HashFamily, Rejection};
use record::{Family, testkit::honest};

#[test]
#[ignore = "heavy: run in the lab"]
fn hash_family_suite() {
    let fam = HashFamily::build(4);
    record::testkit::run_family_suite(&fam, 4);
}

#[test]
#[ignore = "heavy: run in the lab"]
fn honest_proves_and_verifies() {
    let fam = HashFamily::build(4);
    let sc = honest::<hashfam::PoseidonTree>(4, 1);
    let (st, root) = (sc.statement(), sc.root());
    let proof = fam.prove(&st, &root, &sc.w, &sc.paths()).unwrap();
    assert!(fam.verify(&st, &root, &proof));
}

#[test]
#[ignore = "heavy: run in the lab"]
fn proof_hides_witness_config() {
    assert!(HashFamily::build(4).zero_knowledge());
}

#[test]
#[ignore = "heavy: run in the lab"]
fn false_cases_are_rejected_by_the_circuit() {
    let fam = HashFamily::build(4);
    for (name, sc, st) in record::testkit::false_cases::<hashfam::PoseidonTree>(4, 1) {
        let r = fam.prove_explain(&st, &sc.root(), &sc.w, &sc.paths(), true);
        let shown = match &r {
            Err(c) => format!("{c:?}"),
            Ok(p) => format!("Ok (proof of {} bytes)", p.len()),
        };
        println!("{name}: {shown}");
        assert!(
            matches!(r, Err(Rejection::WitnessConflict(_) | Rejection::PublicInputMismatch | Rejection::ProofRejected)),
            "{name}: not rejected by the circuit: {shown}"
        );
    }
}
