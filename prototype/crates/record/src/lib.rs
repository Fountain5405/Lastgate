//! Record definitions shared by both proof families.
mod check;
mod tree;
#[cfg(feature = "testkit")]
pub mod testkit;

pub use check::*;
pub use tree::*;

use blake2::Blake2s256;
use sha2::{Digest, Sha256};

pub const N_IN: usize = 2;
pub const N_OUT: usize = 2;
pub const DOM_OWNER: u8 = 0x01;
pub const DOM_RECORD: u8 = 0x02;
pub const DOM_NULLIFIER: u8 = 0x03;

/// s = SHA-256 of the preimage, b = BLAKE2s-256 of the same preimage.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Pair {
    pub s: [u8; 32],
    pub b: [u8; 32],
}

impl Pair {
    /// s then b.
    pub fn to_bytes(&self) -> [u8; 64] {
        let mut out = [0u8; 64];
        out[..32].copy_from_slice(&self.s);
        out[32..].copy_from_slice(&self.b);
        out
    }
}

pub fn hash_pair(preimage: &[u8]) -> Pair {
    Pair {
        s: Sha256::digest(preimage).into(),
        b: Blake2s256::digest(preimage).into(),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct OwnerTag(pub Pair);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Record(pub Pair);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Nullifier(pub Pair);

/// 64 zero bytes.
pub const EMPTY_RECORD: Record = Record(Pair { s: [0; 32], b: [0; 32] });

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Note {
    pub amount: u64,
    pub owner: OwnerTag,
    pub rho: [u8; 32],
}

/// DOM_OWNER || sk
pub fn owner_preimage(sk: &[u8; 32]) -> [u8; 33] {
    let mut p = [0u8; 33];
    p[0] = DOM_OWNER;
    p[1..].copy_from_slice(sk);
    p
}

/// DOM_RECORD || amount LE(8) || owner.s || owner.b || rho
pub fn record_preimage(n: &Note) -> [u8; 105] {
    let mut p = [0u8; 105];
    p[0] = DOM_RECORD;
    p[1..9].copy_from_slice(&n.amount.to_le_bytes());
    p[9..41].copy_from_slice(&n.owner.0.s);
    p[41..73].copy_from_slice(&n.owner.0.b);
    p[73..].copy_from_slice(&n.rho);
    p
}

/// DOM_NULLIFIER || sk || rho || position LE(8)
pub fn nullifier_preimage(sk: &[u8; 32], rho: &[u8; 32], position: u64) -> [u8; 73] {
    let mut p = [0u8; 73];
    p[0] = DOM_NULLIFIER;
    p[1..33].copy_from_slice(sk);
    p[33..65].copy_from_slice(rho);
    p[65..].copy_from_slice(&position.to_le_bytes());
    p
}

pub fn owner_tag(sk: &[u8; 32]) -> OwnerTag {
    OwnerTag(hash_pair(&owner_preimage(sk)))
}

pub fn record(n: &Note) -> Record {
    Record(hash_pair(&record_preimage(n)))
}

pub fn nullifier(sk: &[u8; 32], rho: &[u8; 32], position: u64) -> Nullifier {
    Nullifier(hash_pair(&nullifier_preimage(sk, rho, position)))
}

#[derive(Clone, Debug)]
pub struct InputWitness {
    pub note: Note,
    pub sk: [u8; 32],
    pub position: u64,
}

#[derive(Clone, Debug)]
pub struct Witness {
    pub inputs: [InputWitness; N_IN],
    pub outputs: [Note; N_OUT],
}

/// The part of the public statement both families share. Each family adds its own tree root.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Statement {
    pub nullifiers: [Nullifier; N_IN],
    pub outputs: [Record; N_OUT],
    pub fee: u64,
}

pub fn statement_of(w: &Witness, fee: u64) -> Statement {
    Statement {
        nullifiers: std::array::from_fn(|i| {
            let x = &w.inputs[i];
            nullifier(&x.sk, &x.note.rho, x.position)
        }),
        outputs: std::array::from_fn(|j| record(&w.outputs[j])),
        fee,
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum ProveError {
    Unsatisfied,
    Backend(String),
}

pub trait Family {
    type Hash: TreeHash;
    const ID: &'static str;
    fn prove(
        &self,
        st: &Statement,
        root: &<Self::Hash as TreeHash>::Node,
        w: &Witness,
        paths: &[Vec<<Self::Hash as TreeHash>::Node>; N_IN],
    ) -> Result<Vec<u8>, ProveError>;
    fn verify(&self, st: &Statement, root: &<Self::Hash as TreeHash>::Node, proof: &[u8]) -> bool;
}

/// Toy SHA-256 tree hash for tests.
#[cfg(test)]
pub(crate) mod toy {
    use super::*;
    pub struct Toy;
    impl TreeHash for Toy {
        type Node = [u8; 32];
        fn leaf(rec: &Record) -> [u8; 32] {
            let mut h = Sha256::new();
            h.update([0u8]);
            h.update(rec.0.to_bytes());
            h.finalize().into()
        }
        fn node(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
            let mut h = Sha256::new();
            h.update([1u8]);
            h.update(l);
            h.update(r);
            h.finalize().into()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preimage_layouts() {
        let sk = [7u8; 32];
        let rho = [9u8; 32];
        let n = Note { amount: 0x0102030405060708, owner: owner_tag(&sk), rho };
        let p = record_preimage(&n);
        assert_eq!(p[0], DOM_RECORD);
        assert_eq!(&p[1..9], &[8, 7, 6, 5, 4, 3, 2, 1]);
        assert_eq!(&p[9..41], &n.owner.0.s);
        assert_eq!(&p[41..73], &n.owner.0.b);
        assert_eq!(&p[73..105], &rho);
        let q = nullifier_preimage(&sk, &rho, 5);
        assert_eq!(q[0], DOM_NULLIFIER);
        assert_eq!(&q[1..33], &sk);
        assert_eq!(&q[33..65], &rho);
        assert_eq!(&q[65..73], &[5, 0, 0, 0, 0, 0, 0, 0]);
        let o = owner_preimage(&sk);
        assert_eq!(o[0], DOM_OWNER);
        assert_eq!(&o[1..], &sk);
    }

    #[test]
    fn pair_is_sha256_and_blake2s() {
        let p = hash_pair(b"abc");
        assert_eq!(p.s[..], sha2::Sha256::digest(b"abc")[..]);
        assert_eq!(p.b[..], blake2::Blake2s256::digest(b"abc")[..]);
        let bytes = p.to_bytes();
        assert_eq!(&bytes[..32], &p.s);
        assert_eq!(&bytes[32..], &p.b);
    }

    #[test]
    fn nullifier_depends_on_position() {
        let (sk, rho) = ([1u8; 32], [2u8; 32]);
        let (a, b) = (nullifier(&sk, &rho, 0), nullifier(&sk, &rho, 1));
        assert_ne!(a.0.s, b.0.s);
        assert_ne!(a.0.b, b.0.b);
    }
}
