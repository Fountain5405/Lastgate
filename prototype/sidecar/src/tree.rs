//! Sparse Merkle tree of depth 32; see the layout file, section 1.
use crate::hash::{Digest, F, h2};
use p3_field::PrimeCharacteristicRing;
use std::collections::HashMap;

pub const DEPTH: usize = 32;

pub struct SparseTree {
    nodes: HashMap<(usize, u32), Digest>,
    empty: [Digest; DEPTH + 1],
}

impl Default for SparseTree {
    fn default() -> Self { Self::new() }
}

impl SparseTree {
    pub fn new() -> Self {
        let mut empty = [[F::ZERO; 8]; DEPTH + 1];
        for k in 0..DEPTH {
            empty[k + 1] = h2(&empty[k], &empty[k]);
        }
        Self { nodes: HashMap::new(), empty }
    }

    fn node(&self, level: usize, pos: u32) -> Digest {
        self.nodes.get(&(level, pos)).copied().unwrap_or(self.empty[level])
    }

    pub fn insert(&mut self, index: u32, leaf: Digest) {
        let mut cur = leaf;
        let mut pos = index;
        for k in 0..DEPTH {
            self.nodes.insert((k, pos), cur);
            let sib = self.node(k, pos ^ 1);
            cur = if pos & 1 == 0 { h2(&cur, &sib) } else { h2(&sib, &cur) };
            pos >>= 1;
        }
        self.nodes.insert((DEPTH, 0), cur);
    }

    pub fn root(&self) -> Digest { self.node(DEPTH, 0) }

    pub fn path(&self, index: u32) -> [Digest; DEPTH] {
        core::array::from_fn(|k| self.node(k, (index >> k) ^ 1))
    }
}

pub fn root_from_path(leaf: &Digest, index: u32, path: &[Digest; DEPTH]) -> Digest {
    let mut cur = *leaf;
    for (k, sib) in path.iter().enumerate() {
        cur = if (index >> k) & 1 == 0 { h2(&cur, sib) } else { h2(sib, &cur) };
    }
    cur
}
