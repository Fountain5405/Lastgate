//! Poseidon membership tree over Goldilocks.
use plonky2::field::goldilocks_field::GoldilocksField as Gl;
use plonky2::field::types::{Field, Field64, PrimeField64};
use plonky2::hash::poseidon::PoseidonHash;
use plonky2::plonk::config::Hasher;
use record::{Record, TreeHash};

pub struct PoseidonTree;

fn hash(input: &[Gl]) -> [u64; 4] {
    PoseidonHash::hash_no_pad(input).elements.map(|e| e.to_canonical_u64())
}

impl TreeHash for PoseidonTree {
    type Node = [u64; 4];

    /// Poseidon over the 16 little-endian u32 limbs of `s || b`.
    fn leaf(rec: &Record) -> [u64; 4] {
        let limbs: Vec<Gl> = rec
            .0
            .to_bytes()
            .chunks(4)
            .map(|c| Gl::from_canonical_u32(u32::from_le_bytes(c.try_into().unwrap())))
            .collect();
        hash(&limbs)
    }

    /// Callers must pass canonical elements (below the Goldilocks prime); anything else panics.
    fn node(l: &[u64; 4], r: &[u64; 4]) -> [u64; 4] {
        let v: Vec<Gl> = l
            .iter()
            .chain(r)
            .map(|&x| {
                assert!(x < Gl::ORDER, "node element {x} is not canonical (at or above the Goldilocks prime)");
                Gl::from_canonical_u64(x)
            })
            .collect();
        hash(&v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use record::{EMPTY_RECORD, Tree, hash_pair, root_from_path};

    fn rec(i: u8) -> Record {
        Record(hash_pair(&[i]))
    }

    #[test]
    fn poseidon_tree_paths_recompute_root() {
        let mut t = Tree::<PoseidonTree>::new(4);
        for i in 0..5 {
            assert_eq!(t.append(&rec(i)), i as u64);
        }
        let root = t.root();
        for pos in 0..16u64 {
            let r = t.get(pos).unwrap_or(EMPTY_RECORD);
            let p = t.path(pos);
            assert_eq!(root_from_path::<PoseidonTree>(&r, pos, &p), Some(root), "position {pos}");
        }
        let p = t.path(0);
        assert_eq!(root_from_path::<PoseidonTree>(&rec(0), 16, &p), None);
        assert_ne!(root_from_path::<PoseidonTree>(&rec(9), 0, &p), Some(root));
    }
}
