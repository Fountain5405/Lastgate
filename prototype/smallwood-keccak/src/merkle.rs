// Copied from prototype/smallwood/src/merkle.rs (D1, commit be5f685). Changes: `Variant` instead of
// `Lambda`; digests are `[u8; 32]` (`Digest`), so no length checks; `root()` returns a copy; the
// `node` accessor is dropped.
//! Merkle tree with batched authentication paths (spec 3.1).
use crate::hash::{TAG_NODE, h};
use crate::params::Proto;

pub type Digest = [u8; 32];

pub struct Tree {
    /// levels[0] are the leaves, levels[h] holds the root.
    levels: Vec<Vec<Digest>>,
}

/// Runs the scan of spec 3.1 on sorted indices, calling `emit(level, sibling index)` in order.
fn scan(log_n: u32, sorted: &[usize], mut emit: impl FnMut(u32, usize)) {
    let mut known = sorted.to_vec();
    for l in 0..log_n {
        let mut next = Vec::with_capacity(known.len());
        let mut i = 0;
        while i < known.len() {
            let x = known[i];
            if x % 2 == 0 && known.get(i + 1) == Some(&(x + 1)) {
                i += 2;
            } else {
                emit(l, x ^ 1);
                i += 1;
            }
            next.push(x >> 1);
        }
        known = next;
    }
}

impl Tree {
    /// Prover side: `leaves` must be a power-of-two number (>= 1) of digests.
    pub fn build(v: impl Into<Proto>, leaves: Vec<Digest>) -> Tree {
        debug_assert!(leaves.len().is_power_of_two());
        let v = v.into();
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let prev = levels.last().unwrap();
            let next = prev.chunks(2).map(|c| h(v, TAG_NODE, &[&c[0], &c[1]])).collect();
            levels.push(next);
        }
        Tree { levels }
    }

    pub fn root(&self) -> Digest {
        self.levels[self.levels.len() - 1][0]
    }

    /// Emitted digests for strictly increasing leaf indices, in the order of spec 3.1.
    pub fn open(&self, sorted_leaves: &[usize]) -> Vec<Digest> {
        debug_assert!(sorted_leaves.windows(2).all(|w| w[0] < w[1]));
        let mut out = Vec::new();
        scan(self.levels.len() as u32 - 1, sorted_leaves, |l, x| out.push(self.levels[l as usize][x]));
        out
    }
}

/// a_MT(E): the number of digests emitted for strictly increasing indices.
pub fn path_len(log_n: u32, sorted_leaves: &[usize]) -> usize {
    let mut n = 0;
    scan(log_n, sorted_leaves, |_, _| n += 1);
    n
}

/// Verifier side. Returns `None` unless the input is well formed and exactly `path_len` siblings are consumed.
pub fn root_from(
    v: impl Into<Proto>,
    log_n: u32,
    sorted_leaves: &[usize],
    leaf_digests: &[Digest],
    siblings: &[Digest],
) -> Option<Digest> {
    let v = v.into();
    if log_n >= usize::BITS - 1
        || sorted_leaves.len() != leaf_digests.len()
        || sorted_leaves.is_empty()
        || sorted_leaves.windows(2).any(|w| w[0] >= w[1])
        || sorted_leaves[sorted_leaves.len() - 1] >> log_n != 0
    {
        return None;
    }
    let mut sib = siblings.iter();
    let mut known: Vec<(usize, Digest)> = sorted_leaves.iter().copied().zip(leaf_digests.iter().copied()).collect();
    for _ in 0..log_n {
        let mut next = Vec::with_capacity(known.len());
        let mut i = 0;
        while i < known.len() {
            let (x, ref u) = known[i];
            let parent = if x % 2 == 0 && known.get(i + 1).is_some_and(|k| k.0 == x + 1) {
                i += 2;
                h(v, TAG_NODE, &[u, &known[i - 1].1])
            } else {
                i += 1;
                let s = sib.next()?;
                if x % 2 == 0 { h(v, TAG_NODE, &[u, s]) } else { h(v, TAG_NODE, &[s, u]) }
            };
            next.push((x >> 1, parent));
        }
        known = next;
    }
    if sib.next().is_some() || known.len() != 1 {
        return None;
    }
    known.pop().map(|k| k.1)
}
