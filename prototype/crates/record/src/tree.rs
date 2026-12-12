//! Append-only Merkle tree, generic over the node hash.
use crate::{EMPTY_RECORD, Record};

pub trait TreeHash {
    type Node: Clone + PartialEq + core::fmt::Debug;
    fn leaf(rec: &Record) -> Self::Node;
    fn node(left: &Self::Node, right: &Self::Node) -> Self::Node;
}

pub struct Tree<H: TreeHash> {
    depth: usize,
    leaves: Vec<Record>,
    /// empty[l] is the root of an all-empty subtree of height l.
    empty: Vec<H::Node>,
}

impl<H: TreeHash> Tree<H> {
    /// All leaves are `H::leaf(&EMPTY_RECORD)`.
    pub fn new(depth: usize) -> Self {
        let mut empty = vec![H::leaf(&EMPTY_RECORD)];
        for l in 0..depth {
            let e = H::node(&empty[l], &empty[l]);
            empty.push(e);
        }
        Tree { depth, leaves: Vec::new(), empty }
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    pub fn len(&self) -> u64 {
        self.leaves.len() as u64
    }

    pub fn is_empty(&self) -> bool {
        self.leaves.is_empty()
    }

    /// Returns the position.
    pub fn append(&mut self, rec: &Record) -> u64 {
        assert!(self.len() < 1u64 << self.depth, "tree full");
        self.leaves.push(*rec);
        self.len() - 1
    }

    pub fn get(&self, position: u64) -> Option<Record> {
        self.leaves.get(usize::try_from(position).ok()?).copied()
    }

    fn node_at(&self, level: usize, idx: u64) -> H::Node {
        if (idx << level) >= self.len() {
            return self.empty[level].clone();
        }
        if level == 0 {
            return H::leaf(&self.leaves[idx as usize]);
        }
        H::node(&self.node_at(level - 1, 2 * idx), &self.node_at(level - 1, 2 * idx + 1))
    }

    pub fn root(&self) -> H::Node {
        self.node_at(self.depth, 0)
    }

    /// Siblings, leaf level first, length = depth; valid for any position < 2^depth.
    pub fn path(&self, position: u64) -> Vec<H::Node> {
        assert!(
            !overflows(position, self.depth),
            "position {position} is not below 2^{}",
            self.depth
        );
        (0..self.depth).map(|i| self.node_at(i, (position >> i) ^ 1)).collect()
    }
}

fn overflows(position: u64, bits: usize) -> bool {
    bits < 64 && position >> bits != 0
}

/// Returns `None` if `position >= 2^path.len()`.
///
/// Bit i of `position` (least significant first) set means the running node is the right child at level i.
pub fn root_from_path<H: TreeHash>(rec: &Record, position: u64, path: &[H::Node]) -> Option<H::Node> {
    if overflows(position, path.len()) {
        return None;
    }
    let mut cur = H::leaf(rec);
    for (i, sib) in path.iter().enumerate() {
        cur = if (position >> i) & 1 == 1 { H::node(sib, &cur) } else { H::node(&cur, sib) };
    }
    Some(cur)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::toy::Toy;
    use crate::{Pair, hash_pair};

    fn rec(i: u8) -> Record {
        Record(hash_pair(&[i]))
    }

    #[test]
    fn tree_paths_recompute_root() {
        let mut t = Tree::<Toy>::new(4);
        for i in 0..5 {
            assert_eq!(t.append(&rec(i)), i as u64);
        }
        assert_eq!(t.len(), 5);
        let root = t.root();
        for pos in 0..16u64 {
            let r = t.get(pos).unwrap_or(EMPTY_RECORD);
            let p = t.path(pos);
            assert_eq!(p.len(), 4);
            assert_eq!(root_from_path::<Toy>(&r, pos, &p), Some(root.clone()), "position {pos}");
        }
        assert_eq!(t.get(2), Some(rec(2)));
        assert_eq!(t.get(5), None);
        let p = t.path(0);
        assert_eq!(root_from_path::<Toy>(&rec(0), 16, &p), None);
        assert_eq!(root_from_path::<Toy>(&rec(0), 1 << 40, &p), None);
        assert_eq!(root_from_path::<Toy>(&rec(0), 0, &[]), Some(Toy::leaf(&rec(0))));
    }

    #[test]
    #[should_panic(expected = "not below")]
    fn path_panics_beyond_depth() {
        Tree::<Toy>::new(4).path(16);
    }

    #[test]
    fn tree_root_changes_on_append() {
        let mut t = Tree::<Toy>::new(4);
        let mut seen = vec![t.root()];
        for i in 0..3 {
            t.append(&rec(i));
            let r = t.root();
            assert!(!seen.contains(&r));
            seen.push(r);
        }
        // appending the empty record to an empty tree leaves the root unchanged
        let mut e = Tree::<Toy>::new(4);
        let before = e.root();
        e.append(&Record(Pair { s: [0; 32], b: [0; 32] }));
        assert_eq!(e.root(), before);
    }
}
