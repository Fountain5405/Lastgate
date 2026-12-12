//! Merkle tree with batched authentication paths (spec 3.1).
use crate::hash::{TAG_NODE, h};
use crate::params::Lambda;

pub struct Tree {
    /// levels[0] are the leaves, levels[h] holds the root.
    levels: Vec<Vec<Vec<u8>>>,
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
    /// Prover side: `leaves` must be a power-of-two number (>= 1) of D-byte digests.
    pub fn build(lambda: Lambda, leaves: Vec<Vec<u8>>) -> Tree {
        debug_assert!(leaves.len().is_power_of_two());
        debug_assert!(leaves.iter().all(|u| u.len() == lambda.digest_len()));
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let prev = levels.last().unwrap();
            let next = prev.chunks(2).map(|c| h(lambda, TAG_NODE, &[&c[0], &c[1]])).collect();
            levels.push(next);
        }
        Tree { levels }
    }

    pub fn root(&self) -> &[u8] {
        &self.levels[self.levels.len() - 1][0]
    }

    /// node(level, index) of spec 3.1.
    pub fn node(&self, level: u32, index: usize) -> &[u8] {
        &self.levels[level as usize][index]
    }

    /// Emitted digests for strictly increasing leaf indices, in the order of spec 3.1.
    pub fn open(&self, sorted_leaves: &[usize]) -> Vec<Vec<u8>> {
        debug_assert!(sorted_leaves.windows(2).all(|w| w[0] < w[1]));
        let mut out = Vec::new();
        scan(self.levels.len() as u32 - 1, sorted_leaves, |l, x| out.push(self.levels[l as usize][x].clone()));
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
    lambda: Lambda,
    log_n: u32,
    sorted_leaves: &[usize],
    leaf_digests: &[Vec<u8>],
    siblings: &[Vec<u8>],
) -> Option<Vec<u8>> {
    let d = lambda.digest_len();
    if log_n >= usize::BITS - 1
        || sorted_leaves.len() != leaf_digests.len()
        || sorted_leaves.is_empty()
        || sorted_leaves.windows(2).any(|w| w[0] >= w[1])
        || sorted_leaves[sorted_leaves.len() - 1] >> log_n != 0
        || leaf_digests.iter().chain(siblings).any(|u| u.len() != d)
    {
        return None;
    }
    let mut sib = siblings.iter();
    let mut known: Vec<(usize, Vec<u8>)> =
        sorted_leaves.iter().copied().zip(leaf_digests.iter().cloned()).collect();
    for _ in 0..log_n {
        let mut next = Vec::with_capacity(known.len());
        let mut i = 0;
        while i < known.len() {
            let (x, ref v) = known[i];
            let parent = if x % 2 == 0 && known.get(i + 1).is_some_and(|k| k.0 == x + 1) {
                i += 2;
                h(lambda, TAG_NODE, &[v, &known[i - 1].1])
            } else {
                i += 1;
                let s = sib.next()?;
                if x % 2 == 0 { h(lambda, TAG_NODE, &[v, s]) } else { h(lambda, TAG_NODE, &[s, v]) }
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
