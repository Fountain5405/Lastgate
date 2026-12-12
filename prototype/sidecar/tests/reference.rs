use p3_field::PrimeCharacteristicRing;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use sidecar::hash::{F, Digest, h2, hs, limbs};
use sidecar::testgen::{random_tx, tx_with};
use sidecar::tree::{DEPTH, SparseTree, root_from_path};
use sidecar::tx::*;

fn rng() -> StdRng { StdRng::seed_from_u64(7) }

fn rand_digest(r: &mut StdRng) -> Digest {
    core::array::from_fn(|_| F::from_u32(r.next_u32() % 1_000_000))
}

#[test]
fn valid_instances_pass() {
    let mut r = rng();
    for _ in 0..200 {
        let (p, w) = random_tx(&mut r);
        assert_eq!(check(&p, &w), Ok(()));
    }
}

#[test]
fn tree_path_roundtrip() {
    let mut r = rng();
    let mut t = SparseTree::new();
    let leaves = [(5u32, rand_digest(&mut r)), (u32::MAX, rand_digest(&mut r))];
    for (i, l) in &leaves { t.insert(*i, *l); }
    for (i, l) in &leaves {
        assert_eq!(root_from_path(l, *i, &t.path(*i)), t.root());
    }
}

#[test]
fn wrong_path() {
    let mut r = rng();
    let (p, mut w) = random_tx(&mut r);
    w.inputs[0].path[3] = rand_digest(&mut r);
    assert_eq!(check(&p, &w), Err(Violation::WrongPath(0)));
}

#[test]
fn wrong_index() {
    let mut r = rng();
    let (p, mut w) = random_tx(&mut r);
    w.inputs[1].index ^= 1 << 9;
    assert_eq!(check(&p, &w), Err(Violation::WrongPath(1)));
}

#[test]
fn wrong_secret() {
    let mut r = rng();
    let (p, mut w) = random_tx(&mut r);
    w.inputs[0].s = rand_digest(&mut r);
    assert_eq!(check(&p, &w), Err(Violation::WrongPath(0)));
}

#[test]
fn wrong_marker() {
    let mut r = rng();
    let (mut p, w) = random_tx(&mut r);
    p.nf[1] = rand_digest(&mut r);
    assert_eq!(check(&p, &w), Err(Violation::WrongMarker(1)));
}

#[test]
fn marker_of_another_record() {
    let mut r = rng();
    let (mut p, w) = random_tx(&mut r);
    p.nf[0] = nf(&mk(&w.inputs[0].s), &input_rec(&w.inputs[1]), w.inputs[1].index);
    assert_eq!(check(&p, &w), Err(Violation::WrongMarker(0)));
}

#[test]
fn altered_amount() {
    let mut r = rng();
    let (p, mut w) = random_tx(&mut r);
    w.inputs[0].v += 1;
    assert_eq!(check(&p, &w), Err(Violation::WrongPath(0)));
}

#[test]
fn altered_output() {
    let mut r = rng();
    let (p, mut w) = random_tx(&mut r);
    w.outputs[1].v += 1;
    assert_eq!(check(&p, &w), Err(Violation::WrongOutputRecord(1)));
}

#[test]
fn unbalanced() {
    let mut r = rng();
    let (p, w) = tx_with([10, 5], [7, 7], 2, [3, 4], &mut r);
    assert_eq!(check(&p, &w), Err(Violation::Unbalanced));
}

#[test]
fn balance_only_mod_2_64() {
    let mut r = rng();
    let (p, w) = tx_with([5, 0], [u64::MAX, 6], 0, [3, 4], &mut r);
    assert_eq!(check(&p, &w), Err(Violation::Unbalanced));
}

#[test]
fn swapped_markers() {
    let mut r = rng();
    let (mut p, w) = random_tx(&mut r);
    p.nf.swap(0, 1);
    assert_eq!(check(&p, &w), Err(Violation::WrongMarker(0)));
}

#[test]
fn same_leaf_twice() {
    let mut r = rng();
    let (mut p, mut w) = random_tx(&mut r);
    w.inputs[1] = w.inputs[0].clone();
    p.nf[1] = p.nf[0];
    assert_eq!(check(&p, &w), Err(Violation::EqualMarkers));
}

#[test]
fn boundaries_pass() {
    let mut r = rng();
    let (p, w) = tx_with([0, u64::MAX], [u64::MAX, 0], 0, [0, u32::MAX], &mut r);
    assert_eq!(check(&p, &w), Ok(()));
}

#[test]
fn public_values_layout() {
    let mut r = rng();
    let (p, _) = random_tx(&mut r);
    let v = p.to_values();
    assert_eq!(v.len(), 52);
    assert_eq!(v[..8], p.root);
    assert_eq!(v[8..16], p.nf[0]);
    assert_eq!(v[16..24], p.nf[1]);
    assert_eq!(v[24..32], p.out_rec[0]);
    assert_eq!(v[32..40], p.out_rec[1]);
    assert_eq!(v[40..44], limbs(p.fee));
    assert_eq!(v[44..52], p.msg);
}

fn f(x: u32) -> F { F::from_u32(x) }

#[test]
fn derived_values_match_written_out_messages() {
    let mut r = rng();
    let [s, rr, rho, a, b] = [(); 5].map(|_| rand_digest(&mut r));
    let v = 0x0004_0003_0002_0001u64;
    let z = F::ZERO;
    assert_eq!(ak(&s), hs(1, &s));
    assert_eq!(mk(&s), hs(2, &s));
    let m: Vec<F> = a.iter().chain(rr.iter()).copied().collect();
    assert_eq!(ok(&a, &rr), hs(3, &m));
    let m: Vec<F> = a.iter().copied()
        .chain([f(1), f(2), f(3), f(4)]).chain(rho[..4].iter().copied())
        .chain(rho[4..].iter().copied()).chain([z; 4]).collect();
    assert_eq!(m.len(), 24);
    assert_eq!(rec(&a, v, &rho), hs(4, &m));
    let m: Vec<F> = a.iter().chain(b.iter()).copied().chain([f(5), f(3), z, z, z, z, z, z]).collect();
    assert_eq!(nf(&a, &b, 0x0003_0005), hs(5, &m));
}

fn leaf_tree(r: &mut StdRng, idx: &[u32]) -> (SparseTree, Vec<Digest>) {
    let mut t = SparseTree::new();
    let ls: Vec<Digest> = idx.iter().map(|_| rand_digest(r)).collect();
    for (i, l) in idx.iter().zip(&ls) { t.insert(*i, *l); }
    (t, ls)
}

fn zero_chain() -> Vec<Digest> {
    let mut z = vec![[F::ZERO; 8]];
    for k in 0..DEPTH { z.push(h2(&z[k], &z[k])); }
    z
}

#[test]
fn single_leaf_at_index_0_and_1() {
    let mut r = rng();
    let z = zero_chain();
    for idx in [0u32, 1] {
        let (t, ls) = leaf_tree(&mut r, &[idx]);
        let mut cur = if idx == 0 { h2(&ls[0], &z[0]) } else { h2(&z[0], &ls[0]) };
        for zk in &z[1..DEPTH] { cur = h2(&cur, zk); }
        assert_eq!(t.root(), cur);
    }
}

#[test]
fn two_leaves_at_2_pow_31() {
    let mut r = rng();
    let z = zero_chain();
    let (t, ls) = leaf_tree(&mut r, &[1 << 31, (1 << 31) + 1]);
    // the pair sits under the right child of the root
    let mut node31 = h2(&ls[0], &ls[1]);
    for zk in &z[1..DEPTH - 1] { node31 = h2(&node31, zk); }
    assert_eq!(t.root(), h2(&z[DEPTH - 1], &node31));
}

#[test]
fn never_inserted_index_verifies_against_zero_leaf() {
    let mut r = rng();
    let (t, _) = leaf_tree(&mut r, &[5, 9]);
    let zero = [F::ZERO; 8];
    assert_eq!(root_from_path(&zero, 6, &t.path(6)), t.root());
    assert_eq!(root_from_path(&zero, 1 << 31, &t.path(1 << 31)), t.root());
}

struct Counter(u32);
impl rand::TryRng for Counter {
    type Error = core::convert::Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> { self.0 += 1; Ok(self.0) }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> { Ok(self.try_next_u32()? as u64) }
    fn try_fill_bytes(&mut self, d: &mut [u8]) -> Result<(), Self::Error> {
        d.fill(self.try_next_u32()? as u8);
        Ok(())
    }
}

#[test]
fn unrelated_leaves_never_land_on_note_indices() {
    for start in 0..400 {
        let (p, w) = tx_with([1, 2], [1, 2], 0, [100, 101], &mut Counter(start));
        assert_eq!(check(&p, &w), Ok(()), "start {start}");
    }
}
