//! Shared scenarios and the family-independent test suite (feature "testkit").
use crate::*;
use rand::{RngCore, SeedableRng, rngs::StdRng};

fn bytes32(rng: &mut StdRng) -> [u8; 32] {
    let mut b = [0u8; 32];
    rng.fill_bytes(&mut b);
    b
}

pub struct Scenario<H: TreeHash> {
    pub tree: Tree<H>,
    pub w: Witness,
    pub fee: u64,
}

impl<H: TreeHash> Scenario<H> {
    pub fn statement(&self) -> Statement {
        statement_of(&self.w, self.fee)
    }
    pub fn root(&self) -> H::Node {
        self.tree.root()
    }
    pub fn paths(&self) -> [Vec<H::Node>; N_IN] {
        // Positions beyond the tree alias onto the low `depth` bits so the prover still gets a path.
        let d = self.tree.depth();
        let mask = if d >= 64 { u64::MAX } else { (1u64 << d) - 1 };
        std::array::from_fn(|i| self.tree.path(self.w.inputs[i].position & mask))
    }
}

/// Mints five notes; the two inputs sit at positions 1 and 3 and are owned by two different secrets.
pub fn scenario<H: TreeHash>(
    depth: usize,
    seed: u64,
    ins: [u64; N_IN],
    outs: [u64; N_OUT],
    fee: u64,
) -> Scenario<H> {
    let mut rng = StdRng::seed_from_u64(seed);
    let sks: [[u8; 32]; 5] = std::array::from_fn(|_| bytes32(&mut rng));
    let mut amounts = [5u64; 5];
    amounts[1] = ins[0];
    amounts[3] = ins[1];
    let notes: [Note; 5] = std::array::from_fn(|i| Note {
        amount: amounts[i],
        owner: owner_tag(&sks[i]),
        rho: bytes32(&mut rng),
    });
    let mut tree = Tree::<H>::new(depth);
    for n in &notes {
        tree.append(&record(n));
    }
    let outputs: [Note; N_OUT] = std::array::from_fn(|j| {
        let sk = bytes32(&mut rng);
        Note { amount: outs[j], owner: owner_tag(&sk), rho: bytes32(&mut rng) }
    });
    let inputs = [
        InputWitness { note: notes[1], sk: sks[1], position: 1 },
        InputWitness { note: notes[3], sk: sks[3], position: 3 },
    ];
    Scenario { tree, w: Witness { inputs, outputs }, fee }
}

/// ins (70, 30), outs (60, 39), fee 1.
pub fn honest<H: TreeHash>(depth: usize, seed: u64) -> Scenario<H> {
    scenario(depth, seed, [70, 30], [60, 39], 1)
}

/// Each entry is a claimed statement, a witness and the paths to hand the prover; every one is false.
pub fn false_cases<H: TreeHash>(depth: usize, seed: u64) -> Vec<(&'static str, Scenario<H>, Statement)> {
    let mut v = Vec::new();
    // Witness-altering case: the claimed statement is recomputed from the altered witness.
    let mut add_w = |name, mut sc: Scenario<H>, f: &dyn Fn(&mut Scenario<H>)| {
        f(&mut sc);
        let st = sc.statement();
        v.push((name, sc, st));
    };
    let h = || honest::<H>(depth, seed);
    add_w("inflate_output", h(), &|s| s.w.outputs[0].amount += 1);
    add_w("wrong_sk", h(), &|s| s.w.inputs[0].sk[0] ^= 1);
    add_w("wrong_position", h(), &|s| s.w.inputs[0].position = 2);
    add_w("wrong_sk_input1", h(), &|s| s.w.inputs[1].sk[0] ^= 1);
    add_w("wrong_position_input1", h(), &|s| s.w.inputs[1].position = 2);
    add_w("empty_leaf", h(), &|s| {
        let pos = s.tree.len();
        s.w.inputs[0] = fresh_input(s.w.inputs[0].note.amount, pos);
    });
    add_w("not_in_tree", h(), &|s| s.w.inputs[0] = fresh_input(s.w.inputs[0].note.amount, 1));
    add_w("not_in_tree_input1", h(), &|s| s.w.inputs[1] = fresh_input(s.w.inputs[1].note.amount, 1));
    add_w("position_alias", h(), &|s| s.w.inputs[0].position += 1 << depth);
    add_w("wraps_u64", scenario(depth, seed, [u64::MAX, 2], [1, 0], 0), &|_| {});
    add_w("wraps_goldilocks", scenario(depth, seed, [0xFFFF_FFFF_0000_0001, 0], [0, 0], 0), &|_| {});
    add_w("deficit_carry_minus_3", scenario(depth, seed, [0, 0], [0xFFFF_FFFF, 0xFFFF_FFFF], 0xFFFF_FFFF), &|_| {});
    // Statement-altering cases: the witness stays honest.
    let mut add_s = |name, f: &dyn Fn(&mut Statement, &Scenario<H>)| {
        let sc = h();
        let mut st = sc.statement();
        f(&mut st, &sc);
        v.push((name, sc, st));
    };
    add_s("fee_understated", &|st, _| st.fee -= 1);
    add_s("wrong_nullifier", &|st, sc| {
        let x = &sc.w.inputs[0];
        st.nullifiers[0] = nullifier(&x.sk, &x.note.rho, x.position + 1);
    });
    add_s("wrong_nullifier_input1", &|st, sc| {
        let x = &sc.w.inputs[1];
        st.nullifiers[1] = nullifier(&x.sk, &x.note.rho, x.position + 1);
    });
    add_s("output_record_mismatch", &|st, sc| st.outputs[1] = record(&sc.w.inputs[0].note));
    v
}

/// A well-formed input whose note was never appended to the tree.
fn fresh_input(amount: u64, position: u64) -> InputWitness {
    let sk = [0xEE; 32];
    InputWitness { note: Note { amount, owner: owner_tag(&sk), rho: [0xEF; 32] }, sk, position }
}

pub fn tampered_statements(st: &Statement) -> Vec<(&'static str, Statement)> {
    let mut v = Vec::new();
    let mut add = |name, f: &dyn Fn(&mut Statement)| {
        let mut t = st.clone();
        f(&mut t);
        v.push((name, t));
    };
    add("fee_plus_one", &|t| t.fee += 1);
    add("nullifier_bit_flipped", &|t| t.nullifiers[0].0.s[0] ^= 1);
    add("nullifier_b_bit_flipped", &|t| t.nullifiers[0].0.b[0] ^= 1);
    add("output_bit_flipped", &|t| t.outputs[0].0.b[0] ^= 1);
    add("output_s_bit_flipped", &|t| t.outputs[0].0.s[0] ^= 1);
    add("nullifiers_swapped", &|t| t.nullifiers.swap(0, 1));
    add("outputs_swapped", &|t| t.outputs.swap(0, 1));
    v
}

pub fn garbage_proofs(valid: &[u8]) -> Vec<(&'static str, Vec<u8>)> {
    let mut flipped = valid.to_vec();
    if !flipped.is_empty() {
        let mid = flipped.len() / 2;
        flipped[mid] ^= 1;
    }
    let mut trailing = valid.to_vec();
    trailing.push(0);
    vec![
        ("empty", vec![]),
        ("truncated_half", valid[..valid.len() / 2].to_vec()),
        ("one_bit_flipped", flipped),
        ("zeros_1mb", vec![0u8; 1 << 20]),
        ("trailing_byte", trailing),
    ]
}

/// Runs everything above against one family and panics with the case name on the first failure.
pub fn run_family_suite<F: Family>(fam: &F, depth: usize) {
    let id = F::ID;
    let sc = honest::<F::Hash>(depth, 1);
    let (st, root) = (sc.statement(), sc.root());
    let proof = fam
        .prove(&st, &root, &sc.w, &sc.paths())
        .unwrap_or_else(|e| panic!("{id}: honest: prove failed: {e:?}"));
    assert!(fam.verify(&st, &root, &proof), "{id}: honest: verify rejected");

    let other_root = honest::<F::Hash>(depth, 2).root();
    assert_ne!(other_root, root, "{id}: different_root: roots coincide");
    assert!(!fam.verify(&st, &other_root, &proof), "{id}: different_root: accepted");

    for (name, sc, claimed) in false_cases::<F::Hash>(depth, 1) {
        let r = fam.prove(&claimed, &sc.root(), &sc.w, &sc.paths());
        assert_eq!(r, Err(ProveError::Unsatisfied), "{id}: false case {name}");
    }
    for (name, t) in tampered_statements(&st) {
        assert!(!fam.verify(&t, &root, &proof), "{id}: tampered statement {name} accepted");
    }
    for (name, g) in garbage_proofs(&proof) {
        assert!(!fam.verify(&st, &root, &g), "{id}: garbage proof {name} accepted");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::toy::Toy;

    fn encode(st: &Statement, root: &[u8; 32]) -> Vec<u8> {
        let mut v = Vec::new();
        for n in &st.nullifiers {
            v.extend(n.0.to_bytes());
        }
        for o in &st.outputs {
            v.extend(o.0.to_bytes());
        }
        v.extend(st.fee.to_le_bytes());
        v.extend(root);
        v
    }

    struct Fake;
    impl Family for Fake {
        type Hash = Toy;
        const ID: &'static str = "fake";
        fn prove(&self, st: &Statement, root: &[u8; 32], w: &Witness, paths: &[Vec<[u8; 32]>; N_IN]) -> Result<Vec<u8>, ProveError> {
            let in_tree = |pos: u64, rec: &Record| {
                (0..N_IN).any(|i| w.inputs[i].position == pos && root_from_path::<Toy>(rec, pos, &paths[i]) == Some(*root))
            };
            check(st, w, &in_tree).map_err(|_| ProveError::Unsatisfied)?;
            Ok(encode(st, root))
        }
        fn verify(&self, st: &Statement, root: &[u8; 32], proof: &[u8]) -> bool {
            proof == encode(st, root)
        }
    }

    /// Honest prove; verify checks only the root embedded at the end of the proof and accepts any
    /// non-empty bytes otherwise (a plain "true for any non-empty string" would already fail the
    /// root check, which is not the stage under test).
    struct LaxVerify;
    impl Family for LaxVerify {
        type Hash = Toy;
        const ID: &'static str = "lax";
        fn prove(&self, st: &Statement, root: &[u8; 32], w: &Witness, paths: &[Vec<[u8; 32]>; N_IN]) -> Result<Vec<u8>, ProveError> {
            Fake.prove(st, root, w, paths)
        }
        fn verify(&self, _: &Statement, root: &[u8; 32], proof: &[u8]) -> bool {
            !proof.is_empty() && proof.ends_with(root)
        }
    }

    struct Broken;
    impl Family for Broken {
        type Hash = Toy;
        const ID: &'static str = "broken";
        fn prove(&self, _: &Statement, _: &[u8; 32], _: &Witness, _: &[Vec<[u8; 32]>; N_IN]) -> Result<Vec<u8>, ProveError> {
            Ok(vec![])
        }
        fn verify(&self, _: &Statement, _: &[u8; 32], _: &[u8]) -> bool {
            true
        }
    }

    #[test]
    fn suite_passes_for_fake_family() {
        run_family_suite(&Fake, 4);
    }

    #[test]
    fn paths_for_aliased_position_use_low_bits() {
        let case = false_cases::<Toy>(4, 1).into_iter().find(|c| c.0 == "position_alias").unwrap();
        let sc = case.1;
        assert_eq!(sc.w.inputs[0].position, 1 + 16);
        assert_eq!(sc.paths()[0], sc.tree.path(1));
    }

    #[test]
    #[should_panic(expected = "tampered statement")]
    fn suite_fails_for_lax_verifier() {
        run_family_suite(&LaxVerify, 4);
    }

    #[test]
    #[should_panic(expected = "different_root")]
    fn suite_fails_for_accept_everything_family() {
        run_family_suite(&Broken, 4);
    }
}
