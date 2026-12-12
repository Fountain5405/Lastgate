//! The two-proof rule. Tests marked `heavy` build real proofs (several GB, about a minute for the
//! fixture) and run in the lab, ideally with `--test-threads=1`; the others run anywhere.
use ark_ff::{BigInteger, PrimeField};
use curvefam::{CurveFamily, Fr, PedersenTree, Trapdoor, break_sim::forge};
use hashfam::{HashFamily, PoseidonTree, Rejection};
use rand::{SeedableRng, rngs::StdRng};
use record::{
    Family, InputWitness, Note, Nullifier, Pair, ProveError, Record, Statement, Witness, nullifier, owner_tag,
    record, root_from_path, statement_of,
};
use std::sync::OnceLock;
use twoproofs::{
    Families, Ledger, Reject, Transaction, build_tx, check_curve_proof_only, check_proofs,
};

const DEPTH: usize = 4;
const FEE: u64 = 1;

/// Five minted notes; the ones at positions 1 and 3 (70 and 30) are spent by the honest transaction.
const AMOUNTS: [u64; 5] = [5, 70, 6, 30, 7];

fn sk(i: u8) -> [u8; 32] {
    [10 + i; 32]
}
fn rho(i: u8) -> [u8; 32] {
    [20 + i; 32]
}
fn minted(i: usize) -> Note {
    Note { amount: AMOUNTS[i], owner: owner_tag(&sk(i as u8)), rho: rho(i as u8) }
}
/// Output notes of the honest transaction: owner secrets 91 and 92, rho 93 and 94.
fn out_note(j: usize, amount: u64) -> Note {
    Note { amount, owner: owner_tag(&[91 + j as u8; 32]), rho: [93 + j as u8; 32] }
}

/// A new ledger holding the five minted notes.
fn fresh_ledger() -> Ledger {
    let mut l = Ledger::new(DEPTH);
    for i in 0..5 {
        assert_eq!(l.mint(&record(&minted(i))), i as u64);
    }
    l
}

fn input(i: usize) -> InputWitness {
    InputWitness { note: minted(i), sk: sk(i as u8), position: i as u64 }
}

/// Inputs 70 + 30; outputs 60 + 39; fee 1.
fn honest_witness() -> Witness {
    Witness { inputs: [input(1), input(3)], outputs: [out_note(0, 60), out_note(1, 39)] }
}

/// Spends the honest transaction's two outputs (positions 5 and 6 once it is applied).
fn follow_up_witness() -> Witness {
    let spend = |j: usize, amount: u64| InputWitness {
        note: out_note(j, amount),
        sk: [91 + j as u8; 32],
        position: 5 + j as u64,
    };
    Witness {
        inputs: [spend(0, 60), spend(1, 39)],
        outputs: [
            Note { amount: 55, owner: owner_tag(&[95; 32]), rho: [96; 32] },
            Note { amount: 43, owner: owner_tag(&[97; 32]), rho: [98; 32] },
        ],
    }
}

fn fixture() -> &'static (Families, Trapdoor) {
    static F: OnceLock<(Families, Trapdoor)> = OnceLock::new();
    F.get_or_init(|| {
        let (curve, td) = CurveFamily::setup(DEPTH, &mut StdRng::seed_from_u64(5));
        (Families { curve, hash: HashFamily::build(DEPTH) }, td)
    })
}

fn families() -> &'static Families {
    &fixture().0
}

/// The honest transaction, built against `fresh_ledger()`.
fn honest() -> &'static Transaction {
    static T: OnceLock<Transaction> = OnceLock::new();
    T.get_or_init(|| build_tx(families(), &fresh_ledger(), &honest_witness(), FEE).expect("honest proves"))
}

/// A second honest transaction over a different statement: inputs at positions 0 and 2 (5 + 6),
/// outputs 6 + 4, fee 1.
fn honest_b() -> &'static Transaction {
    static T: OnceLock<Transaction> = OnceLock::new();
    T.get_or_init(|| {
        let w = Witness { inputs: [input(0), input(2)], outputs: [out_note(0, 6), out_note(1, 4)] };
        build_tx(families(), &fresh_ledger(), &w, FEE).expect("second honest tx proves")
    })
}

fn forge_curve(td: &Trapdoor, st: &Statement, tx_with_roots: &Transaction) -> Vec<u8> {
    let (rc, _) = tx_with_roots.roots().expect("canonical roots");
    forge(&families().curve, td, st, &rc, &mut StdRng::seed_from_u64(11))
}

fn pair(x: u8) -> Pair {
    Pair { s: [x; 32], b: [x + 1; 32] }
}

/// A transaction with dummy proofs and the ledger's current roots; for tests that never reach the proofs.
fn dummy_tx(l: &Ledger) -> Transaction {
    let (root_curve, root_hash) = l.roots();
    Transaction {
        st: Statement {
            nullifiers: [Nullifier(pair(1)), Nullifier(pair(3))],
            outputs: [Record(pair(5)), Record(pair(7))],
            fee: FEE,
        },
        root_curve,
        root_hash,
        curve_proof: vec![1, 2, 3],
        hash_proof: vec![4, 5, 6, 7, 8],
    }
}

// ---- light tests: no proofs, run anywhere ----

#[test]
fn serialisation_round_trips() {
    let tx = dummy_tx(&fresh_ledger());
    let b = tx.to_bytes();
    assert_eq!(Transaction::from_bytes(&b), Some(tx.clone()));
    let mut longer = b.clone();
    longer.push(0);
    assert_eq!(Transaction::from_bytes(&longer), None);
    assert_eq!(Transaction::from_bytes(&b[..b.len() - 1]), None);
    assert_eq!(Transaction::from_bytes(&[]), None);
    // empty proofs round-trip too
    let empty = Transaction { curve_proof: vec![], hash_proof: vec![], ..tx };
    assert_eq!(Transaction::from_bytes(&empty.to_bytes()), Some(empty));
}

#[test]
fn duplicate_nullifier_in_tx() {
    let l = fresh_ledger();
    let mut tx = dummy_tx(&l);
    assert_eq!(l.precheck(&tx), Ok(()));
    tx.st.nullifiers[1] = tx.st.nullifiers[0];
    assert_eq!(l.precheck(&tx), Err(Reject::DuplicateNullifier));
}

#[test]
fn unknown_root_is_rejected() {
    let mut l = fresh_ledger();
    let (curve_a, _) = l.roots();
    l.mint(&record(&minted(0)));
    let (_, hash_b) = l.roots();
    // each root is one the ledger has had, but never together
    let mut tx = dummy_tx(&l);
    assert_eq!(l.precheck(&tx), Ok(()));
    tx.root_curve = curve_a;
    tx.root_hash = hash_b;
    assert_eq!(l.precheck(&tx), Err(Reject::UnknownRoot));
    // a root the ledger never had
    tx.root_curve = [0; 32];
    tx.root_hash = [0; 32];
    assert_eq!(l.precheck(&tx), Err(Reject::UnknownRoot));
}

#[test]
fn noncanonical_root_rejected() {
    let l = fresh_ledger();
    let mut tx = dummy_tx(&l);
    tx.root_curve = [0xff; 32];
    assert_eq!(l.precheck(&tx), Err(Reject::Malformed));
    let mut tx = dummy_tx(&l);
    tx.root_hash[..8].copy_from_slice(&0xFFFF_FFFF_0000_0001u64.to_le_bytes());
    assert_eq!(l.precheck(&tx), Err(Reject::Malformed));
    // the last element is checked too
    let mut tx = dummy_tx(&l);
    tx.root_hash[24..].copy_from_slice(&u64::MAX.to_le_bytes());
    assert_eq!(l.precheck(&tx), Err(Reject::Malformed));
}

#[test]
fn full_tree_is_rejected_before_any_change() {
    let mut l = Ledger::new(2);
    for i in 0..4 {
        l.mint(&record(&minted(i)));
    }
    let tx = dummy_tx(&l);
    assert_eq!(l.precheck(&tx), Err(Reject::TreeFull));
    // one free leaf is still not enough for two outputs
    let mut l = Ledger::new(2);
    for i in 0..3 {
        l.mint(&record(&minted(i)));
    }
    assert_eq!(l.precheck(&dummy_tx(&l)), Err(Reject::TreeFull));
    // two free leaves fit
    let mut l = Ledger::new(2);
    for i in 0..2 {
        l.mint(&record(&minted(i)));
    }
    assert_eq!(l.precheck(&dummy_tx(&l)), Ok(()));
}

#[test]
fn hostile_length_prefix_is_rejected() {
    let b = dummy_tx(&fresh_ledger()).to_bytes();
    // fixed fields: 2 nullifiers + 2 outputs (64 each), fee, two roots
    let mut hostile = b[..4 * 64 + 8 + 64].to_vec();
    hostile.extend_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(Transaction::from_bytes(&hostile), None);
    hostile.extend_from_slice(&[0; 16]);
    assert_eq!(Transaction::from_bytes(&hostile), None);
}

#[test]
fn root_exactly_at_modulus_is_malformed() {
    let l = fresh_ledger();
    let mut tx = dummy_tx(&l);
    tx.root_curve = Fr::MODULUS.to_bytes_le().try_into().expect("32 bytes");
    assert_eq!(l.precheck(&tx), Err(Reject::Malformed));
    let mut tx = dummy_tx(&l);
    tx.root_hash[16..24].copy_from_slice(&0xFFFF_FFFF_0000_0001u64.to_le_bytes());
    assert_eq!(l.precheck(&tx), Err(Reject::Malformed));
}

// ---- heavy tests: real proofs ----

#[test]
#[ignore = "heavy: run in the lab"]
fn honest_tx_is_applied_and_outputs_become_spendable() {
    let f = families();
    let mut l = fresh_ledger();
    assert_eq!(l.apply(f, honest()), Ok(()));
    assert_ne!(l.roots(), fresh_ledger().roots());
    let second = build_tx(f, &l, &follow_up_witness(), FEE).expect("outputs are spendable");
    assert_eq!(l.apply(f, &second), Ok(()));
}

#[test]
#[ignore = "heavy: run in the lab"]
fn double_spend_is_rejected() {
    let mut l = fresh_ledger();
    assert_eq!(l.apply(families(), honest()), Ok(()));
    let roots = l.roots();
    // the transaction's own roots are now stale, but still known: the spent set is what stops it
    assert_eq!(l.apply(families(), honest()), Err(Reject::AlreadySpent));
    assert_eq!(l.roots(), roots);
}

#[test]
#[ignore = "heavy: run in the lab"]
fn duplicate_nullifier_in_tx_leaves_ledger_unchanged() {
    let f = families();
    let mut l = fresh_ledger();
    let roots = l.roots();
    let mut tx = honest().clone();
    tx.st.nullifiers[1] = tx.st.nullifiers[0];
    assert_eq!(l.apply(f, &tx), Err(Reject::DuplicateNullifier));
    assert_eq!(l.roots(), roots);
    // nothing was marked spent: the honest transaction still applies
    assert_eq!(l.apply(f, honest()), Ok(()));
}

#[test]
#[ignore = "heavy: run in the lab"]
fn tampered_statement_fails_both_proofs() {
    let (f, td) = fixture();
    let mut tx = honest().clone();
    assert_eq!(check_proofs(f, &tx), Ok(()));
    tx.st.fee += 1;
    assert_eq!(check_proofs(f, &tx), Err(Reject::CurveProof));
    tx.curve_proof = forge_curve(td, &tx.st, &tx);
    assert_eq!(check_curve_proof_only(f, &tx), Ok(()));
    assert_eq!(check_proofs(f, &tx), Err(Reject::HashProof));
}

#[test]
#[ignore = "heavy: run in the lab"]
fn proofs_from_another_tx_do_not_transfer() {
    let f = families();
    let (a, b) = (honest(), honest_b());
    assert_ne!(a.st, b.st);
    assert_eq!((a.root_curve, a.root_hash), (b.root_curve, b.root_hash));
    let with = |curve: &Transaction, hash: &Transaction| Transaction {
        st: b.st.clone(),
        curve_proof: curve.curve_proof.clone(),
        hash_proof: hash.hash_proof.clone(),
        ..b.clone()
    };
    // B's statement carries B's curve proof and A's hash proof: only the hash proof fails
    assert_eq!(check_proofs(f, &with(b, a)), Err(Reject::HashProof));
    // B's statement carries A's curve proof and B's hash proof: only the curve proof fails
    assert_eq!(check_proofs(f, &with(a, b)), Err(Reject::CurveProof));
    // both of A's proofs on B's statement: both fail, the curve proof is reported
    assert_eq!(check_proofs(f, &with(a, a)), Err(Reject::CurveProof));
    assert_eq!(fresh_ledger().apply(f, &with(a, a)), Err(Reject::CurveProof));
    // sanity: B on its own is valid
    assert_eq!(check_proofs(f, &with(b, b)), Ok(()));
}

#[test]
#[ignore = "heavy: run in the lab"]
fn missing_or_garbage_proof_is_rejected() {
    let f = families();
    let tx = |curve: Option<Vec<u8>>, hash: Option<Vec<u8>>| {
        let mut t = honest().clone();
        t.curve_proof = curve.unwrap_or(t.curve_proof);
        t.hash_proof = hash.unwrap_or(t.hash_proof);
        t
    };
    assert_eq!(check_proofs(f, &tx(None, Some(vec![]))), Err(Reject::HashProof));
    assert_eq!(check_proofs(f, &tx(Some(vec![]), None)), Err(Reject::CurveProof));
    assert_eq!(check_proofs(f, &tx(Some(vec![]), Some(vec![]))), Err(Reject::CurveProof));
    assert_eq!(check_proofs(f, &tx(None, Some(vec![0xAB; 1000]))), Err(Reject::HashProof));
    assert_eq!(check_proofs(f, &tx(Some(vec![0xAB; 48]), None)), Err(Reject::CurveProof));
    let mut cut = honest().hash_proof.clone();
    cut.pop();
    assert_eq!(check_proofs(f, &tx(None, Some(cut))), Err(Reject::HashProof));
    let mut longer = honest().curve_proof.clone();
    longer.push(0);
    assert_eq!(check_proofs(f, &tx(Some(longer), None)), Err(Reject::CurveProof));
}

#[test]
#[ignore = "heavy: run in the lab"]
fn a_broken_curve_alone_cannot_counterfeit() {
    let (f, td) = fixture();
    // outputs (1_000_000, 39) from inputs (70, 30)
    let mut inflated = honest_witness();
    inflated.outputs[0].amount = 1_000_000;
    let mut l = fresh_ledger();
    // a) the honest prover refuses
    assert_eq!(build_tx(f, &l, &inflated, FEE), Err(ProveError::Unsatisfied));
    // ... and each family alone refuses, with its own root and paths
    let st = statement_of(&inflated, FEE);
    let ps: [_; 2] = std::array::from_fn(|i| l.paths(inflated.inputs[i].position));
    let (rc, rh) = honest().roots().expect("canonical roots");
    let curve_paths = std::array::from_fn(|i| ps[i].0.clone());
    let hash_paths = std::array::from_fn(|i| ps[i].1.clone());
    assert_eq!(f.curve.prove(&st, &rc, &inflated, &curve_paths), Err(ProveError::Unsatisfied));
    assert_eq!(f.hash.prove(&st, &rh, &inflated, &hash_paths), Err(ProveError::Unsatisfied));
    // the hash family's cause is a conflict between wires, not a precheck
    assert!(matches!(
        f.hash.prove_explain(&st, &rh, &inflated, &hash_paths, true),
        Err(Rejection::WitnessConflict(_))
    ));
    // b) a forged curve proof plus the honest hash proof: a single-guard chain accepts, the rule does not
    let mut tx = honest().clone();
    tx.curve_proof = forge_curve(td, &st, &tx);
    tx.st = st;
    assert_eq!(check_curve_proof_only(f, &tx), Ok(()));
    assert_eq!(check_proofs(f, &tx), Err(Reject::HashProof));
    // c) the ledger rejects it and keeps its state
    let roots = l.roots();
    assert_eq!(l.apply(f, &tx), Err(Reject::HashProof));
    assert_eq!(l.roots(), roots);
    assert_eq!(l.apply(f, honest()), Ok(())); // nullifiers were not marked spent
}

#[test]
#[ignore = "heavy: run in the lab"]
fn a_broken_curve_alone_cannot_double_spend() {
    let (f, td) = fixture();
    let mut l = fresh_ledger();
    assert_eq!(l.apply(f, honest()), Ok(()));
    let roots = l.roots();
    // control: the same transaction again is stopped by the spent set
    assert_eq!(l.precheck(honest()), Err(Reject::AlreadySpent));
    // the same two notes under fresh spent-markers; everything else is the honest transaction's
    let w = honest_witness();
    let st = Statement {
        nullifiers: std::array::from_fn(|i| {
            let x = &w.inputs[i];
            nullifier(&x.sk, &x.note.rho, x.position + 1)
        }),
        outputs: honest().st.outputs,
        fee: FEE,
    };
    let mut tx = Transaction { st: st.clone(), ..honest().clone() };
    tx.curve_proof = forge_curve(td, &st, &tx);
    let h = honest();
    assert_eq!((tx.root_curve, tx.root_hash), (h.root_curve, h.root_hash));
    assert_eq!((tx.st.outputs, tx.st.fee), (h.st.outputs, h.st.fee));
    assert_eq!(tx.hash_proof, h.hash_proof);
    assert!((0..2).all(|i| tx.st.nullifiers[i] != h.st.nullifiers[i]));
    assert_eq!(l.precheck(&tx), Ok(()));
    assert_eq!(check_curve_proof_only(f, &tx), Ok(()));
    assert_eq!(check_proofs(f, &tx), Err(Reject::HashProof));
    assert_eq!(l.apply(f, &tx), Err(Reject::HashProof));
    assert_eq!(l.roots(), roots);
    // the fresh spent-markers were not recorded: the same transaction fails on its proof again
    assert_eq!(l.apply(f, &tx), Err(Reject::HashProof));
    assert_eq!(l.roots(), roots);
    // the honest hash prover cannot supply the missing proof: the spent-markers are bound in the
    // public values. Once with the honest transaction's root and paths, once with the current ones.
    let (_, old_root) = h.roots().expect("canonical roots");
    let (_, new_root) = tx.roots().expect("canonical roots");
    assert_eq!(old_root, new_root);
    let old = fresh_ledger();
    let paths_of = |l: &Ledger| -> [Vec<[u64; 4]>; 2] { std::array::from_fn(|i| l.paths(w.inputs[i].position).1) };
    assert_eq!(f.hash.prove_explain(&st, &old_root, &w, &paths_of(&old), true), Err(Rejection::PublicInputMismatch));
    let (_, cur_root) = dummy_tx(&l).roots().expect("canonical roots");
    assert_eq!(f.hash.prove_explain(&st, &cur_root, &w, &paths_of(&l), true), Err(Rejection::PublicInputMismatch));
}

#[test]
fn both_trees_hold_the_same_leaves() {
    let l = fresh_ledger();
    let (root_curve, root_hash) = dummy_tx(&l).roots().expect("canonical roots");
    for i in 0..5 {
        let rec = record(&minted(i));
        let (pc, ph) = l.paths(i as u64);
        assert_eq!(root_from_path::<PedersenTree>(&rec, i as u64, &pc), Some(root_curve), "curve, position {i}");
        assert_eq!(root_from_path::<PoseidonTree>(&rec, i as u64, &ph), Some(root_hash), "hash, position {i}");
    }
}
