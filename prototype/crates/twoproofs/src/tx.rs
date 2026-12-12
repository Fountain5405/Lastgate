use ark_ff::{BigInt, PrimeField};
use curvefam::{CurveFamily, Fr};
use hashfam::HashFamily;
use record::{Family, N_IN, N_OUT, Nullifier, Pair, Record, Statement};

pub struct Families {
    pub curve: CurveFamily,
    pub hash: HashFamily,
}

/// The Goldilocks prime; every hash-root element must be below it.
const GOLDILOCKS: u64 = 0xFFFF_FFFF_0000_0001;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Transaction {
    pub st: Statement,
    /// `Fr`, canonical little-endian.
    pub root_curve: [u8; 32],
    /// Four Goldilocks elements, each a canonical little-endian u64.
    pub root_hash: [u8; 32],
    pub curve_proof: Vec<u8>,
    pub hash_proof: Vec<u8>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Reject {
    Malformed,
    UnknownRoot,
    DuplicateNullifier,
    AlreadySpent,
    TreeFull,
    CurveProof,
    HashProof,
}

pub(crate) fn encode_curve_root(x: &Fr) -> [u8; 32] {
    let mut o = [0u8; 32];
    for (i, l) in x.into_bigint().0.iter().enumerate() {
        o[8 * i..8 * i + 8].copy_from_slice(&l.to_le_bytes());
    }
    o
}

pub(crate) fn encode_hash_root(x: &[u64; 4]) -> [u8; 32] {
    let mut o = [0u8; 32];
    for (i, l) in x.iter().enumerate() {
        o[8 * i..8 * i + 8].copy_from_slice(&l.to_le_bytes());
    }
    o
}

fn limbs(b: &[u8; 32]) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn take<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (h, t) = b.split_at_checked(n)?;
    *b = t;
    Some(h)
}

fn take_pair(b: &mut &[u8]) -> Option<Pair> {
    let p = take(b, 64)?;
    Some(Pair { s: p[..32].try_into().ok()?, b: p[32..].try_into().ok()? })
}

fn take_proof(b: &mut &[u8]) -> Option<Vec<u8>> {
    let n = u32::from_le_bytes(take(b, 4)?.try_into().ok()?);
    Some(take(b, usize::try_from(n).ok()?)?.to_vec())
}

impl Transaction {
    /// The two roots decoded; `None` if either is not canonical (at or above its modulus).
    pub fn roots(&self) -> Option<(Fr, [u64; 4])> {
        let h = limbs(&self.root_hash);
        let c = Fr::from_bigint(BigInt::new(limbs(&self.root_curve)))?;
        h.iter().all(|&x| x < GOLDILOCKS).then_some((c, h))
    }

    /// Nullifiers, outputs, fee (LE), both roots, then each proof with a u32 LE length prefix.
    /// A proof longer than `u32::MAX` bytes is not supported (this panics); the Groth16 proof was 192 bytes
    /// and the Plonky2 proof 168,628 bytes in the recorded runs (`prototype/results/`), so it cannot happen with these families.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut v = Vec::new();
        for p in self.st.nullifiers.iter().map(|n| &n.0).chain(self.st.outputs.iter().map(|o| &o.0)) {
            v.extend_from_slice(&p.to_bytes());
        }
        v.extend_from_slice(&self.st.fee.to_le_bytes());
        v.extend_from_slice(&self.root_curve);
        v.extend_from_slice(&self.root_hash);
        for p in [&self.curve_proof, &self.hash_proof] {
            v.extend_from_slice(&u32::try_from(p.len()).expect("proof under 4 GiB").to_le_bytes());
            v.extend_from_slice(p);
        }
        v
    }

    /// `None` on any trailing or missing byte.
    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let b = &mut b;
        let nullifiers = [(); N_IN].map(|_| take_pair(b).map(Nullifier));
        let outputs = [(); N_OUT].map(|_| take_pair(b).map(Record));
        let fee = u64::from_le_bytes(take(b, 8)?.try_into().ok()?);
        let root_curve = take(b, 32)?.try_into().ok()?;
        let root_hash = take(b, 32)?.try_into().ok()?;
        let curve_proof = take_proof(b)?;
        let hash_proof = take_proof(b)?;
        let [Some(n0), Some(n1)] = nullifiers else { return None };
        let [Some(o0), Some(o1)] = outputs else { return None };
        b.is_empty().then_some(Transaction {
            st: Statement { nullifiers: [n0, n1], outputs: [o0, o1], fee },
            root_curve,
            root_hash,
            curve_proof,
            hash_proof,
        })
    }
}

/// The rule. Both proofs are always evaluated; if both fail, `CurveProof` is reported.
/// Returns `Malformed` if either root is not canonical, `CurveProof` if the curve proof fails, and
/// `HashProof` if only the hash proof fails.
pub fn check_proofs(f: &Families, tx: &Transaction) -> Result<(), Reject> {
    let (rc, rh) = tx.roots().ok_or(Reject::Malformed)?;
    let curve_ok = f.curve.verify(&tx.st, &rc, &tx.curve_proof);
    let hash_ok = f.hash.verify(&tx.st, &rh, &tx.hash_proof);
    match (curve_ok, hash_ok) {
        (true, true) => Ok(()),
        (false, _) => Err(Reject::CurveProof),
        (true, false) => Err(Reject::HashProof),
    }
}

/// What a single-guard chain would do: it looks at the curve proof alone. Exists only so tests can show
/// what such a chain would accept; the ledger never uses it.
pub fn check_curve_proof_only(f: &Families, tx: &Transaction) -> Result<(), Reject> {
    let (rc, _) = tx.roots().ok_or(Reject::Malformed)?;
    f.curve.verify(&tx.st, &rc, &tx.curve_proof).then_some(()).ok_or(Reject::CurveProof)
}
