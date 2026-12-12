//! Pedersen membership tree on Jubjub: native hash and the matching gadgets.
use ark_crypto_primitives::crh::{
    CRHScheme, CRHSchemeGadget,
    injective_map::{PedersenCRHCompressor, TECompressor},
    pedersen::{self, Window, constraints::{CRHGadget, CRHParametersVar}},
};
use ark_ed_on_bls12_381::{EdwardsProjective, constraints::EdwardsVar};
use ark_ff::{BigInteger, PrimeField};
use ark_r1cs_std::{
    alloc::AllocVar, boolean::Boolean, convert::ToBytesGadget, fields::fp::FpVar,
    prelude::CondSelectGadget, uint8::UInt8,
};
use ark_relations::gr1cs::{ConstraintSystemRef, SynthesisError};
use rand::{SeedableRng, rngs::StdRng};
use record::{Record, TreeHash};
use std::sync::OnceLock;

use crate::Fr;

#[derive(Clone)]
struct W;
impl Window for W {
    const WINDOW_SIZE: usize = 4;
    const NUM_WINDOWS: usize = 128;
}

type Crh = PedersenCRHCompressor<EdwardsProjective, TECompressor, W>;
type CrhVar = CRHGadget<EdwardsProjective, EdwardsVar, W>;
pub(crate) type ParamsVar = CRHParametersVar<EdwardsProjective, EdwardsVar>;

fn params() -> &'static pedersen::Parameters<EdwardsProjective> {
    static P: OnceLock<pedersen::Parameters<EdwardsProjective>> = OnceLock::new();
    P.get_or_init(|| {
        let mut rng = StdRng::from_seed(*b"two-proofs prototype pedersen v0");
        Crh::setup(&mut rng).expect("pedersen setup")
    })
}

/// Note: the Pedersen hash of all-zero input is the identity point, whose x-coordinate is 0, so the
/// empty leaf and every empty subtree root are 0. This is harmless at a fixed depth because a spender
/// would still need a record whose SHA-256 and BLAKE2s digests are all zero, but it must be revisited
/// for any variable-depth use.
pub struct PedersenTree;

fn fr_bytes(x: &Fr) -> Vec<u8> {
    x.into_bigint().to_bytes_le()
}

impl TreeHash for PedersenTree {
    type Node = Fr;
    fn leaf(rec: &Record) -> Fr {
        Crh::evaluate(params(), rec.0.to_bytes().as_slice()).expect("pedersen leaf")
    }
    fn node(l: &Fr, r: &Fr) -> Fr {
        let mut m = fr_bytes(l);
        m.extend(fr_bytes(r));
        Crh::evaluate(params(), m.as_slice()).expect("pedersen node")
    }
}

pub(crate) fn params_var(cs: ConstraintSystemRef<Fr>) -> Result<ParamsVar, SynthesisError> {
    ParamsVar::new_constant(cs, params())
}

/// Leaf hash of the 64 record bytes.
pub(crate) fn leaf_var(p: &ParamsVar, rec: &[UInt8<Fr>]) -> Result<FpVar<Fr>, SynthesisError> {
    Ok(CrhVar::evaluate(p, rec)?.x)
}

/// Node hash; both children are turned into their unique 32-byte encodings.
pub(crate) fn node_var(p: &ParamsVar, l: &FpVar<Fr>, r: &FpVar<Fr>) -> Result<FpVar<Fr>, SynthesisError> {
    let mut m = l.to_bytes_le()?;
    m.extend(r.to_bytes_le()?);
    Ok(CrhVar::evaluate(p, &m)?.x)
}

/// One level up the path: `right` true means the running node is the right child.
pub(crate) fn level_var(
    p: &ParamsVar,
    cur: &FpVar<Fr>,
    sib: &FpVar<Fr>,
    right: &Boolean<Fr>,
) -> Result<FpVar<Fr>, SynthesisError> {
    let l = FpVar::conditionally_select(right, sib, cur)?;
    let r = FpVar::conditionally_select(right, cur, sib)?;
    node_var(p, &l, &r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_r1cs_std::{GR1CSVar, alloc::AllocVar};
    use ark_relations::gr1cs::ConstraintSystem;
    use ark_std::UniformRand;
    use rand::SeedableRng;
    use record::{EMPTY_RECORD, Tree, hash_pair, root_from_path};

    #[test]
    fn pedersen_tree_paths_recompute_root() {
        let mut t = Tree::<PedersenTree>::new(4);
        for i in 0..5u8 {
            assert_eq!(t.append(&Record(hash_pair(&[i]))), i as u64);
        }
        let root = t.root();
        for pos in 0..16u64 {
            let r = t.get(pos).unwrap_or(EMPTY_RECORD);
            let p = t.path(pos);
            assert_eq!(root_from_path::<PedersenTree>(&r, pos, &p), Some(root), "position {pos}");
        }
        assert_ne!(root, Tree::<PedersenTree>::new(4).root());
    }

    #[test]
    fn pedersen_node_gadget_matches_native() {
        let mut rng = StdRng::seed_from_u64(7);
        let cs = ConstraintSystem::<Fr>::new_ref();
        let p = params_var(cs.clone()).unwrap();
        for _ in 0..8 {
            let (l, r) = (Fr::rand(&mut rng), Fr::rand(&mut rng));
            let lv = FpVar::new_witness(cs.clone(), || Ok(l)).unwrap();
            let rv = FpVar::new_witness(cs.clone(), || Ok(r)).unwrap();
            assert_eq!(node_var(&p, &lv, &rv).unwrap().value().unwrap(), PedersenTree::node(&l, &r));
        }
        let rec = Record(hash_pair(b"leaf"));
        let bytes = UInt8::new_witness_vec(cs.clone(), &rec.0.to_bytes().map(Some)).unwrap();
        assert_eq!(leaf_var(&p, &bytes).unwrap().value().unwrap(), PedersenTree::leaf(&rec));
        assert!(cs.is_satisfied().unwrap());
    }
}
