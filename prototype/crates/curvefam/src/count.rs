//! Constraint counts: per gadget and for the whole circuit.
use ark_r1cs_std::{alloc::AllocVar, boolean::Boolean, fields::fp::FpVar, uint8::UInt8};
use ark_relations::gr1cs::{ConstraintSynthesizer, ConstraintSystem, SynthesisMode};

use crate::Fr;
use crate::circuit::{StatementCircuit, blake2s_var, sha256_var};
use crate::tree::{level_var, params_var};

pub struct Breakdown {
    pub sha256_per_block: usize,
    pub blake2s_per_block: usize,
    pub pedersen_per_level: usize,
    pub total: usize,
}

/// Constraints of the whole statement circuit at this depth (shape only, no witness).
pub(crate) fn circuit_constraints(depth: usize) -> usize {
    let cs = ConstraintSystem::<Fr>::new_ref();
    cs.set_mode(SynthesisMode::Setup);
    StatementCircuit { depth, a: None }.generate_constraints(cs.clone()).unwrap();
    cs.num_constraints()
}

pub fn count_constraints(depth: usize) -> Breakdown {
    let cs = ConstraintSystem::<Fr>::new_ref();
    cs.set_mode(SynthesisMode::Setup);
    let msg = UInt8::new_witness_vec(cs.clone(), &[None::<u8>; 55]).unwrap(); // one block each
    let n0 = cs.num_constraints();
    sha256_var(&msg).unwrap();
    let n1 = cs.num_constraints();
    blake2s_var(&msg).unwrap();
    let n2 = cs.num_constraints();
    let p = params_var(cs.clone()).unwrap();
    let cur = FpVar::new_witness(cs.clone(), || Ok(Fr::from(0u64))).unwrap();
    let sib = FpVar::new_witness(cs.clone(), || Ok(Fr::from(0u64))).unwrap();
    let bit = Boolean::new_witness(cs.clone(), || Ok(false)).unwrap();
    let n3 = cs.num_constraints();
    let _ = level_var(&p, &cur, &sib, &bit).unwrap();
    let n4 = cs.num_constraints();
    Breakdown {
        sha256_per_block: n1 - n0,
        blake2s_per_block: n2 - n1,
        pedersen_per_level: n4 - n3,
        total: circuit_constraints(depth),
    }
}
