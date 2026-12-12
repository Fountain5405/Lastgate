//! Reference checker for the statement relations.
use crate::{N_IN, N_OUT, Record, Statement, Witness, nullifier, owner_tag, record};

#[derive(Debug, PartialEq, Eq)]
pub enum StatementError {
    NotOwner(usize),
    NotInTree(usize),
    WrongNullifier(usize),
    WrongOutput(usize),
    Unbalanced,
}

/// Reference checker. `in_tree(position, record)` answers membership.
pub fn check(
    st: &Statement,
    w: &Witness,
    in_tree: &dyn Fn(u64, &Record) -> bool,
) -> Result<(), StatementError> {
    for i in 0..N_IN {
        let x = &w.inputs[i];
        if x.note.owner != owner_tag(&x.sk) {
            return Err(StatementError::NotOwner(i));
        }
        if !in_tree(x.position, &record(&x.note)) {
            return Err(StatementError::NotInTree(i));
        }
        if st.nullifiers[i] != nullifier(&x.sk, &x.note.rho, x.position) {
            return Err(StatementError::WrongNullifier(i));
        }
    }
    for j in 0..N_OUT {
        if st.outputs[j] != record(&w.outputs[j]) {
            return Err(StatementError::WrongOutput(j));
        }
    }
    let ins: u128 = w.inputs.iter().map(|x| x.note.amount as u128).sum();
    let outs: u128 = w.outputs.iter().map(|n| n.amount as u128).sum::<u128>() + st.fee as u128;
    if ins != outs {
        return Err(StatementError::Unbalanced);
    }
    Ok(())
}

#[cfg(all(test, feature = "testkit"))]
mod tests {
    use super::*;
    use crate::testkit::{false_cases, honest};
    use crate::toy::Toy;
    use StatementError::*;

    fn run(sc: &crate::testkit::Scenario<Toy>, st: &Statement) -> Result<(), StatementError> {
        check(st, &sc.w, &|p, r| sc.tree.get(p) == Some(*r))
    }

    #[test]
    fn check_accepts_honest() {
        let sc = honest::<Toy>(4, 1);
        assert_eq!(run(&sc, &sc.statement()), Ok(()));
    }

    #[test]
    fn check_rejects_every_false_case() {
        let cases = false_cases::<Toy>(4, 1);
        assert_eq!(cases.len(), 16);
        for (name, sc, st) in &cases {
            let r = run(sc, st);
            let want = match *name {
                "inflate_output" | "wraps_u64" | "wraps_goldilocks" | "deficit_carry_minus_3" | "fee_understated" => Unbalanced,
                "wrong_sk" => NotOwner(0),
                "wrong_sk_input1" => NotOwner(1),
                "empty_leaf" | "not_in_tree" | "wrong_position" | "position_alias" => NotInTree(0),
                "not_in_tree_input1" | "wrong_position_input1" => NotInTree(1),
                "wrong_nullifier" => WrongNullifier(0),
                "wrong_nullifier_input1" => WrongNullifier(1),
                "output_record_mismatch" => WrongOutput(1),
                other => panic!("unknown case {other}"),
            };
            assert_eq!(r, Err(want), "{name}");
        }
    }
}
