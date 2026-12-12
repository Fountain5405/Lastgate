use crate::tx::{Families, Reject, Transaction, check_proofs, encode_curve_root, encode_hash_root};
use curvefam::{Fr, PedersenTree};
use hashfam::PoseidonTree;
use record::{Family, N_OUT, Nullifier, ProveError, Record, Tree, Witness, statement_of};
use std::collections::HashSet;

/// A toy ledger: a Pedersen tree and a Poseidon tree over the same records, a spent set, and every
/// pair of roots the two trees have had together.
pub struct Ledger {
    curve: Tree<PedersenTree>,
    hash: Tree<PoseidonTree>,
    spent: HashSet<Nullifier>,
    seen: HashSet<([u8; 32], [u8; 32])>,
}

impl Ledger {
    pub fn new(depth: usize) -> Self {
        let mut l = Ledger {
            curve: Tree::new(depth),
            hash: Tree::new(depth),
            spent: HashSet::new(),
            seen: HashSet::new(),
        };
        l.remember();
        l
    }

    fn remember(&mut self) {
        let r = self.roots();
        self.seen.insert(r);
    }

    fn append(&mut self, rec: &Record) -> u64 {
        self.hash.append(rec);
        self.curve.append(rec)
    }

    /// Adds a record with no proof. Stands in for coinbase and for the migration that precedes the rule.
    /// Panics if the trees are full; it is test setup, and `apply` checks capacity instead.
    pub fn mint(&mut self, rec: &Record) -> u64 {
        let p = self.append(rec);
        self.remember();
        p
    }

    pub fn roots(&self) -> ([u8; 32], [u8; 32]) {
        (encode_curve_root(&self.curve.root()), encode_hash_root(&self.hash.root()))
    }

    pub fn paths(&self, position: u64) -> (Vec<Fr>, Vec<[u64; 4]>) {
        (self.curve.path(position), self.hash.path(position))
    }

    /// Every check of `apply` that comes before the proofs, in order: roots decode (else Malformed) ->
    /// the root PAIR is one this ledger has had (else UnknownRoot) -> nullifiers distinct within the
    /// transaction (else DuplicateNullifier) -> none already spent (else AlreadySpent) -> room for the
    /// outputs in the trees (else TreeFull).
    pub fn precheck(&self, tx: &Transaction) -> Result<(), Reject> {
        tx.roots().ok_or(Reject::Malformed)?;
        if !self.seen.contains(&(tx.root_curve, tx.root_hash)) {
            return Err(Reject::UnknownRoot);
        }
        let n = &tx.st.nullifiers;
        if n[0] == n[1] {
            return Err(Reject::DuplicateNullifier);
        }
        if n.iter().any(|x| self.spent.contains(x)) {
            return Err(Reject::AlreadySpent);
        }
        let d = self.curve.depth();
        if d < 64 && self.curve.len() + N_OUT as u64 > 1 << d {
            return Err(Reject::TreeFull);
        }
        Ok(())
    }

    /// `precheck`, then `check_proofs`. On success: record nullifiers, append outputs to both trees.
    /// On failure: no state change.
    pub fn apply(&mut self, f: &Families, tx: &Transaction) -> Result<(), Reject> {
        self.precheck(tx)?;
        check_proofs(f, tx)?;
        self.spent.extend(tx.st.nullifiers);
        for o in &tx.st.outputs {
            self.append(o);
        }
        self.remember();
        Ok(())
    }
}

/// Proves `w` under both families against the ledger's current roots.
pub fn build_tx(f: &Families, l: &Ledger, w: &Witness, fee: u64) -> Result<Transaction, ProveError> {
    let d = l.curve.depth();
    if d < 64 && w.inputs.iter().any(|x| x.position >> d != 0) {
        return Err(ProveError::Unsatisfied);
    }
    let st = statement_of(w, fee);
    let ps = std::array::from_fn::<_, 2, _>(|i| l.paths(w.inputs[i].position));
    let curve_paths = std::array::from_fn(|i| ps[i].0.clone());
    let hash_paths = std::array::from_fn(|i| ps[i].1.clone());
    let (rc, rh) = (l.curve.root(), l.hash.root());
    let curve_proof = f.curve.prove(&st, &rc, w, &curve_paths)?;
    let hash_proof = f.hash.prove(&st, &rh, w, &hash_paths)?;
    Ok(Transaction {
        st,
        root_curve: encode_curve_root(&rc),
        root_hash: encode_hash_root(&rh),
        curve_proof,
        hash_proof,
    })
}
