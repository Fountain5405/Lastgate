//! The full statement circuit (relations 1 to 6 of statement-v0) and its `Family` implementation.
use crate::tree::PoseidonTree;
use crate::{Builder, ByteT, C, D, F, add_virtual_bytes, blake2s, constant_bytes, pack_u32_le, set_bytes, sha256};
use plonky2::field::types::{Field, Field64};
use plonky2::hash::hash_types::{HashOut, HashOutTarget};
use plonky2::hash::poseidon::PoseidonHash;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_data::{CircuitConfig, CircuitData};
use plonky2::plonk::proof::ProofWithPublicInputs;
use record::{DOM_NULLIFIER, DOM_OWNER, DOM_RECORD, Family, N_IN, N_OUT, ProveError, Statement, Witness};
use std::panic::{AssertUnwindSafe, catch_unwind};

struct InputT {
    sk: Vec<ByteT>,
    amount: Vec<ByteT>,
    rho: Vec<ByteT>,
    dirs: Vec<BoolTarget>,
    sibs: Vec<HashOutTarget>,
}

struct OutputT {
    amount: Vec<ByteT>,
    owner: Vec<ByteT>,
    rho: Vec<ByteT>,
}

pub struct HashFamily {
    depth: usize,
    data: CircuitData<F, C, D>,
    ins: Vec<InputT>,
    outs: Vec<OutputT>,
    /// carry of the low-limb balance, plus 2 (range-checked to 3 bits)
    carry_plus_2: Target,
    fee: [Target; 2],
}

/// SHA-256 and BLAKE2s-256 of the same bytes, `s || b`.
fn hash_pair(b: &mut Builder, pre: &[ByteT]) -> Vec<ByteT> {
    let mut v = sha256(b, pre).to_vec();
    v.extend(blake2s(b, pre));
    v
}

/// Little-endian u32 limbs of a byte string.
fn limbs(b: &mut Builder, bytes: &[ByteT]) -> Vec<Target> {
    bytes.chunks(4).map(|c| pack_u32_le(b, c)).collect()
}

fn record_hash(b: &mut Builder, amount: &[ByteT], owner: &[ByteT], rho: &[ByteT]) -> Vec<ByteT> {
    let mut pre = constant_bytes(b, &[DOM_RECORD]);
    pre.extend_from_slice(amount);
    pre.extend_from_slice(owner);
    pre.extend_from_slice(rho);
    hash_pair(b, &pre)
}

fn halves(b: &mut Builder, amount: &[ByteT]) -> (Target, Target) {
    (pack_u32_le(b, &amount[..4]), pack_u32_le(b, &amount[4..]))
}

/// Limbs of the public values for a statement and root, in circuit order.
fn public_inputs(st: &Statement, root: &[u64; 4]) -> Vec<F> {
    let mut v: Vec<F> = root.iter().map(|&x| F::from_canonical_u64(x)).collect();
    let pairs = st.nullifiers.iter().map(|n| n.0).chain(st.outputs.iter().map(|o| o.0));
    for p in pairs {
        for c in p.to_bytes().chunks(4) {
            v.push(F::from_canonical_u32(u32::from_le_bytes(c.try_into().unwrap())));
        }
    }
    v.push(F::from_canonical_u32(st.fee as u32));
    v.push(F::from_canonical_u32((st.fee >> 32) as u32));
    v
}

impl HashFamily {
    pub fn build(depth: usize) -> Self {
        Self::build_with(depth, true)
    }

    /// Deliberately unsound: the balance carry is not range-checked, so a Goldilocks wrap balances.
    /// It exists only to show that a test depends on the range check; never use it for anything else.
    #[cfg(feature = "test-hooks")]
    #[doc(hidden)]
    pub fn build_unsound_without_carry_range_check(depth: usize) -> Self {
        Self::build_with(depth, false)
    }

    fn build_with(depth: usize, range_check_carry: bool) -> Self {
        assert!(depth <= 64, "position is a u64");
        let mut b = Builder::new(CircuitConfig::standard_recursion_zk_config());
        let zero = b._false();
        let (mut pub_in, mut pub_out) = (Vec::new(), Vec::new());
        let (mut in_lo, mut in_hi) = (Vec::new(), Vec::new());
        let mut root: Option<HashOutTarget> = None;
        let mut ins = Vec::new();
        for _ in 0..N_IN {
            let sk = add_virtual_bytes(&mut b, 32);
            let amount = add_virtual_bytes(&mut b, 8);
            let rho = add_virtual_bytes(&mut b, 32);
            let dirs: Vec<BoolTarget> = (0..depth).map(|_| b.add_virtual_bool_target_safe()).collect();
            let sibs: Vec<HashOutTarget> = (0..depth).map(|_| b.add_virtual_hash()).collect();
            // 1: owner tag
            let mut pre = constant_bytes(&mut b, &[DOM_OWNER]);
            pre.extend_from_slice(&sk);
            let owner = hash_pair(&mut b, &pre);
            // 2: record
            let rec = record_hash(&mut b, &amount, &owner, &rho);
            // 3: membership; only `depth` position bits are free, the rest of the 8 bytes is zero
            let leaf: Vec<Target> = limbs(&mut b, &rec);
            let mut cur = b.hash_n_to_hash_no_pad::<PoseidonHash>(leaf);
            for (&d, sib) in dirs.iter().zip(&sibs) {
                let left: Vec<Target> = (0..4).map(|k| b.select(d, sib.elements[k], cur.elements[k])).collect();
                let right: Vec<Target> = (0..4).map(|k| b.select(d, cur.elements[k], sib.elements[k])).collect();
                cur = b.hash_n_to_hash_no_pad::<PoseidonHash>([left, right].concat());
            }
            match root {
                None => root = Some(cur),
                Some(r) => b.connect_hashes(r, cur),
            }
            // 4: nullifier
            let position: Vec<ByteT> = (0..8)
                .map(|j| ByteT(std::array::from_fn(|i| dirs.get(8 * j + i).copied().unwrap_or(zero))))
                .collect();
            let mut pre = constant_bytes(&mut b, &[DOM_NULLIFIER]);
            pre.extend_from_slice(&sk);
            pre.extend_from_slice(&rho);
            pre.extend(position);
            let nf = hash_pair(&mut b, &pre);
            pub_in.extend(limbs(&mut b, &nf));
            let (lo, hi) = halves(&mut b, &amount);
            in_lo.push(lo);
            in_hi.push(hi);
            ins.push(InputT { sk, amount, rho, dirs, sibs });
        }
        // 5: output records
        let (mut out_lo, mut out_hi) = (Vec::new(), Vec::new());
        let mut outs = Vec::new();
        for _ in 0..N_OUT {
            let amount = add_virtual_bytes(&mut b, 8);
            let owner = add_virtual_bytes(&mut b, 64);
            let rho = add_virtual_bytes(&mut b, 32);
            let rec = record_hash(&mut b, &amount, &owner, &rho);
            pub_out.extend(limbs(&mut b, &rec));
            let (lo, hi) = halves(&mut b, &amount);
            out_lo.push(lo);
            out_hi.push(hi);
            outs.push(OutputT { amount, owner, rho });
        }
        // 6: balance over the integers, in two 32-bit limbs with a small signed carry c
        let fee = [b.add_virtual_target(), b.add_virtual_target()];
        b.range_check(fee[0], 32);
        b.range_check(fee[1], 32);
        let carry_plus_2 = b.add_virtual_target();
        if range_check_carry {
            b.range_check(carry_plus_2, 3);
        }
        let c = b.add_const(carry_plus_2, F::NEG_ONE.double());
        let lhs = b.add_many(&in_lo);
        let spent = b.add_many(out_lo.iter().chain(&fee[..1]));
        let diff = b.sub(lhs, spent);
        let shifted = b.mul_const(F::from_canonical_u64(1 << 32), c);
        b.connect(diff, shifted);
        let hi_in = b.add_many(in_hi.iter().chain(&[c]));
        let hi_out = b.add_many(out_hi.iter().chain(&fee[1..]));
        b.connect(hi_in, hi_out);

        b.register_public_inputs(&root.unwrap().elements);
        b.register_public_inputs(&pub_in);
        b.register_public_inputs(&pub_out);
        b.register_public_inputs(&fee);
        let data = b.build::<C>();
        HashFamily { depth, data, ins, outs, carry_plus_2, fee }
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    /// Read-only access to the circuit data, for measurement programs.
    #[cfg(feature = "test-hooks")]
    pub fn circuit_data(&self) -> &CircuitData<F, C, D> {
        &self.data
    }

    pub fn degree_bits(&self) -> usize {
        self.data.common.degree_bits()
    }

    pub fn zero_knowledge(&self) -> bool {
        self.data.common.config.zero_knowledge
    }

    /// `carry` overrides the computed balance carry (test hook); `None` uses the floor carry.
    fn witness(
        &self,
        st: &Statement,
        w: &Witness,
        paths: &[Vec<[u64; 4]>; N_IN],
        carry: Option<i64>,
    ) -> anyhow::Result<PartialWitness<F>> {
        let mut pw = PartialWitness::new();
        let (mut in_lo, mut out_lo) = (0i128, 0i128);
        for ((t, x), path) in self.ins.iter().zip(&w.inputs).zip(paths) {
            anyhow::ensure!(path.len() == self.depth, "path length");
            set_bytes(&mut pw, &t.sk, &x.sk)?;
            set_bytes(&mut pw, &t.amount, &x.note.amount.to_le_bytes())?;
            set_bytes(&mut pw, &t.rho, &x.note.rho)?;
            for (i, &d) in t.dirs.iter().enumerate() {
                pw.set_bool_target(d, (x.position >> i) & 1 == 1)?;
            }
            for (s, node) in t.sibs.iter().zip(path) {
                anyhow::ensure!(node.iter().all(|&e| e < F::ORDER), "non-canonical node");
                pw.set_hash_target(*s, HashOut::from_vec(node.iter().map(|&e| F::from_canonical_u64(e)).collect()))?;
            }
            in_lo += (x.note.amount & 0xFFFF_FFFF) as i128;
        }
        for (t, n) in self.outs.iter().zip(&w.outputs) {
            set_bytes(&mut pw, &t.amount, &n.amount.to_le_bytes())?;
            set_bytes(&mut pw, &t.owner, &n.owner.0.to_bytes())?;
            set_bytes(&mut pw, &t.rho, &n.rho)?;
            out_lo += (n.amount & 0xFFFF_FFFF) as i128;
        }
        pw.set_target(self.fee[0], F::from_canonical_u32(st.fee as u32))?;
        pw.set_target(self.fee[1], F::from_canonical_u32((st.fee >> 32) as u32))?;
        // An inconsistent carry only makes the circuit unsatisfiable, which is the intended outcome.
        let c = carry
            .unwrap_or_else(|| (in_lo - out_lo - (st.fee & 0xFFFF_FFFF) as i128).div_euclid(1 << 32) as i64);
        pw.set_target(self.carry_plus_2, F::from_noncanonical_i64(c + 2))?;
        Ok(pw)
    }
}

/// Why `prove_explain` refused or failed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Rejection {
    /// The caller's input is malformed (for example a path of the wrong length). Not a statement about truth.
    Caller(String),
    /// A position at or above 2^depth: no such leaf.
    PositionOutOfRange,
    /// Witness generation found two different values for one wire: a constraint cannot be met.
    WitnessConflict(String),
    /// A proof was produced, but the public values the circuit computed differ from the claimed statement.
    PublicInputMismatch,
    /// A proof was produced with matching public values, but it does not verify.
    ProofRejected,
    /// The backend panicked. The payload is kept.
    ///
    /// An unsatisfied gate that is not a copy constraint surfaces as this panic ("Quotient has failed, the
    /// vanishing polynomial is not divisible by Z_H", plonk/prover.rs). The test case `deficit_carry_minus_3`
    /// shows that a carry of -3 gives a clean conflict and not a panic; it does not exercise the range
    /// check, because `diff != c * 2^32` conflicts regardless. `tests/carry.rs` covers the range check.
    Panic(String),
    /// The backend prover returned an error that is not a witness conflict (for example "generators
    /// weren't run", an unset wire, which would be a wiring bug in the circuit).
    Prover(String),
}

fn to_prove_error(r: Rejection) -> ProveError {
    match r {
        Rejection::PositionOutOfRange
        | Rejection::WitnessConflict(_)
        | Rejection::PublicInputMismatch
        | Rejection::ProofRejected => ProveError::Unsatisfied,
        Rejection::Caller(m) | Rejection::Panic(m) | Rejection::Prover(m) => ProveError::Backend(m),
    }
}

impl HashFamily {
    /// `skip_prechecks = true` skips every check done in ordinary code before the circuit runs
    /// (position range and root canonicality), so that only the circuit can reject.
    /// With prechecks skipped, a position is reduced to its low `depth` bits when the witness is filled.
    pub fn prove_explain(
        &self,
        st: &Statement,
        root: &[u64; 4],
        w: &Witness,
        paths: &[Vec<[u64; 4]>; N_IN],
        skip_prechecks: bool,
    ) -> Result<Vec<u8>, Rejection> {
        self.prove_with_carry(st, root, w, paths, skip_prechecks, None)
    }

    /// Like `prove_explain(.., true)`, but the balance carry is `carry` instead of the floor carry.
    /// It sets one target, `carry_plus_2` (to `carry + 2` as a field element, so a negative carry is
    /// `p - |carry|`); the circuit derives the carry `c = carry_plus_2 - 2` and the range-check bits
    /// from that target itself, and the prover sets no other value from the carry.
    #[cfg(feature = "test-hooks")]
    #[doc(hidden)]
    pub fn prove_explain_with_carry(
        &self,
        st: &Statement,
        root: &[u64; 4],
        w: &Witness,
        paths: &[Vec<[u64; 4]>; N_IN],
        carry: i64,
    ) -> Result<Vec<u8>, Rejection> {
        self.prove_with_carry(st, root, w, paths, true, Some(carry))
    }

    fn prove_with_carry(
        &self,
        st: &Statement,
        root: &[u64; 4],
        w: &Witness,
        paths: &[Vec<[u64; 4]>; N_IN],
        skip_prechecks: bool,
        carry: Option<i64>,
    ) -> Result<Vec<u8>, Rejection> {
        // Malformed input, not a check of the statement's truth: never skipped.
        if root.iter().any(|&e| e >= F::ORDER) {
            return Err(Rejection::Caller("root element is not canonical".into()));
        }
        if !skip_prechecks && w.inputs.iter().any(|x| self.depth < 64 && x.position >> self.depth != 0) {
            return Err(Rejection::PositionOutOfRange);
        }
        let expected = public_inputs(st, root);
        let run = || -> Result<Vec<u8>, Rejection> {
            let pw = self.witness(st, w, paths, carry).map_err(|e| Rejection::Caller(e.to_string()))?;
            let proof = self.data.prove(pw).map_err(|e| {
                let m = e.to_string();
                if m.contains("was set twice with different values") {
                    Rejection::WitnessConflict(m)
                } else {
                    Rejection::Prover(m)
                }
            })?;
            if proof.public_inputs != expected {
                return Err(Rejection::PublicInputMismatch);
            }
            self.data.verify(proof.clone()).map_err(|_| Rejection::ProofRejected)?;
            Ok(proof.to_bytes())
        };
        catch_unwind(AssertUnwindSafe(run)).unwrap_or_else(|p| {
            let m = p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()));
            Err(Rejection::Panic(m.unwrap_or_else(|| "non-string panic".into())))
        })
    }
}

impl Family for HashFamily {
    type Hash = PoseidonTree;
    const ID: &'static str = "hash/plonky2-poseidon-goldilocks";

    fn prove(
        &self,
        st: &Statement,
        root: &[u64; 4],
        w: &Witness,
        paths: &[Vec<[u64; 4]>; N_IN],
    ) -> Result<Vec<u8>, ProveError> {
        self.prove_explain(st, root, w, paths, false).map_err(to_prove_error)
    }

    fn verify(&self, st: &Statement, root: &[u64; 4], proof: &[u8]) -> bool {
        if root.iter().any(|&e| e >= F::ORDER) {
            return false;
        }
        let run = || -> anyhow::Result<()> {
            let p = ProofWithPublicInputs::from_bytes(proof.to_vec(), &self.data.common)?;
            anyhow::ensure!(p.public_inputs == public_inputs(st, root), "public inputs differ");
            // Plonky2 ignores trailing bytes; accept only the canonical encoding.
            anyhow::ensure!(p.to_bytes() == proof, "non-canonical encoding");
            self.data.verify(p)
        };
        matches!(catch_unwind(AssertUnwindSafe(run)), Ok(Ok(())))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejections_map_to_prove_errors() {
        use Rejection::*;
        for r in [PositionOutOfRange, WitnessConflict("x".into()), PublicInputMismatch, ProofRejected] {
            assert_eq!(to_prove_error(r), ProveError::Unsatisfied);
        }
        assert_eq!(to_prove_error(Caller("m".into())), ProveError::Backend("m".into()));
        assert_eq!(to_prove_error(Panic("p".into())), ProveError::Backend("p".into()));
        assert_eq!(to_prove_error(Prover("q".into())), ProveError::Backend("q".into()));
    }
}
