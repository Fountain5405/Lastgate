//! The statement circuit (relations 1 to 6 of statement-v0) over BLS12-381's scalar field.
use ark_crypto_primitives::{
    crh::sha256::constraints::Sha256Gadget, prf::blake2s::constraints::evaluate_blake2s,
};
use ark_ff::PrimeField;
use ark_r1cs_std::{
    alloc::AllocVar, boolean::Boolean, convert::{ToBitsGadget, ToBytesGadget}, eq::EqGadget,
    fields::{FieldVar, fp::FpVar}, uint8::UInt8,
};
use ark_relations::gr1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError};
use record::{DOM_NULLIFIER, DOM_OWNER, DOM_RECORD, N_IN, N_OUT, Pair, Statement, Witness};

use crate::Fr;
use crate::tree::{ParamsVar, leaf_var, level_var, params_var};

type Bytes = Vec<UInt8<Fr>>;

pub struct Assignment {
    pub root: Fr,
    pub st: Statement,
    pub w: Witness,
    pub paths: [Vec<Fr>; N_IN],
}

/// `a == None` is the shape-only circuit used for setup and counting.
pub struct StatementCircuit {
    pub depth: usize,
    pub a: Option<Assignment>,
}

pub(crate) fn sha256_var(data: &[UInt8<Fr>]) -> Result<Bytes, SynthesisError> {
    Ok(Sha256Gadget::digest(data)?.0)
}

pub(crate) fn blake2s_var(data: &[UInt8<Fr>]) -> Result<Bytes, SynthesisError> {
    let bits: Vec<_> = data.iter().flat_map(|b| b.to_bits_le().unwrap()).collect();
    let mut out = Vec::new();
    for w in evaluate_blake2s(&bits)? {
        out.extend(w.to_bytes_le()?);
    }
    Ok(out)
}

fn hash_pair_var(msg: &[UInt8<Fr>]) -> Result<(Bytes, Bytes), SynthesisError> {
    Ok((sha256_var(msg)?, blake2s_var(msg)?))
}

fn witness_bytes(cs: &ConstraintSystemRef<Fr>, v: Option<&[u8]>, n: usize) -> Result<Bytes, SynthesisError> {
    let vals: Vec<Option<u8>> = match v {
        Some(b) => b.iter().map(|x| Some(*x)).collect(),
        None => vec![None; n],
    };
    UInt8::new_witness_vec(cs.clone(), &vals)
}

fn dom(d: u8) -> UInt8<Fr> {
    UInt8::constant(d)
}

fn le_fr(b: &[u8]) -> Fr {
    Fr::from_le_bytes_mod_order(b)
}

/// Public field elements for one 32-byte digest: bytes 0..16 and 16..32 as little-endian integers.
fn digest_inputs(cs: &ConstraintSystemRef<Fr>, d: Option<&[u8; 32]>) -> Result<[FpVar<Fr>; 2], SynthesisError> {
    let mk = |r: std::ops::Range<usize>| {
        FpVar::new_input(cs.clone(), || d.map(|d| le_fr(&d[r])).ok_or(SynthesisError::AssignmentMissing))
    };
    Ok([mk(0..16)?, mk(16..32)?])
}

fn bytes_to_fp(b: &[UInt8<Fr>]) -> Result<FpVar<Fr>, SynthesisError> {
    let bits: Vec<Boolean<Fr>> = b.iter().flat_map(|x| x.to_bits_le().unwrap()).collect();
    Boolean::le_bits_to_fp(&bits)
}

/// Binds a 32-byte digest to its two public elements (128 bits each, so no wrap).
fn bind(d: &[UInt8<Fr>], pubs: &[FpVar<Fr>; 2]) -> Result<(), SynthesisError> {
    bytes_to_fp(&d[..16])?.enforce_equal(&pubs[0])?;
    bytes_to_fp(&d[16..])?.enforce_equal(&pubs[1])
}

fn pair_inputs(cs: &ConstraintSystemRef<Fr>, p: Option<&Pair>) -> Result<[[FpVar<Fr>; 2]; 2], SynthesisError> {
    Ok([digest_inputs(cs, p.map(|p| &p.s))?, digest_inputs(cs, p.map(|p| &p.b))?])
}

fn bind_pair(s: &[UInt8<Fr>], b: &[UInt8<Fr>], pubs: &[[FpVar<Fr>; 2]; 2]) -> Result<(), SynthesisError> {
    bind(s, &pubs[0])?;
    bind(b, &pubs[1])
}

fn record_preimage(amount: &[UInt8<Fr>], os: &[UInt8<Fr>], ob: &[UInt8<Fr>], rho: &[UInt8<Fr>]) -> Bytes {
    let mut m = vec![dom(DOM_RECORD)];
    for part in [amount, os, ob, rho] {
        m.extend_from_slice(part);
    }
    m
}

impl ConstraintSynthesizer<Fr> for StatementCircuit {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Result<(), SynthesisError> {
        let depth = self.depth;
        assert!(depth <= 64);
        let a = self.a.as_ref();
        let params: ParamsVar = params_var(cs.clone())?;

        // Public inputs, in the order documented for `public_inputs`.
        let root = FpVar::new_input(cs.clone(), || a.map(|a| a.root).ok_or(SynthesisError::AssignmentMissing))?;
        let mut nf_pub = Vec::new();
        for i in 0..N_IN {
            nf_pub.push(pair_inputs(&cs, a.map(|a| &a.st.nullifiers[i].0))?);
        }
        let mut out_pub = Vec::new();
        for j in 0..N_OUT {
            out_pub.push(pair_inputs(&cs, a.map(|a| &a.st.outputs[j].0))?);
        }
        let fee = FpVar::new_input(cs.clone(), || a.map(|a| Fr::from(a.st.fee)).ok_or(SynthesisError::AssignmentMissing))?;

        let mut sum_in = FpVar::<Fr>::zero();
        for i in 0..N_IN {
            let x = a.map(|a| &a.w.inputs[i]);
            let sk = witness_bytes(&cs, x.map(|x| &x.sk[..]), 32)?;
            let rho = witness_bytes(&cs, x.map(|x| &x.note.rho[..]), 32)?;
            let ab = x.map(|x| x.note.amount.to_le_bytes());
            let amount = witness_bytes(&cs, ab.as_ref().map(|b| &b[..]), 8)?;
            let pos: Vec<Boolean<Fr>> = (0..depth)
                .map(|k| Boolean::new_witness(cs.clone(), || x.map(|x| (x.position >> k) & 1 == 1).ok_or(SynthesisError::AssignmentMissing)))
                .collect::<Result<_, _>>()?;

            // 1. owner tag, 2. record hash
            let mut m = vec![dom(DOM_OWNER)];
            m.extend(sk.iter().cloned());
            let (os, ob) = hash_pair_var(&m)?;
            let (rs, rb) = hash_pair_var(&record_preimage(&amount, &os, &ob, &rho))?;

            // 3. membership under the public root
            let mut cur = leaf_var(&params, &[rs, rb].concat())?;
            for (k, bit) in pos.iter().enumerate() {
                let sib = FpVar::new_witness(cs.clone(), || {
                    a.map(|a| a.paths[i][k]).ok_or(SynthesisError::AssignmentMissing)
                })?;
                cur = level_var(&params, &cur, &sib, bit)?;
            }
            cur.enforce_equal(&root)?;

            // 4. nullifier; the 8 position bytes carry the path bits, higher bits are constant zero
            let pos_bytes: Bytes = (0..8)
                .map(|j| {
                    let bits: Vec<_> = (0..8).map(|k| pos.get(8 * j + k).cloned().unwrap_or(Boolean::FALSE)).collect();
                    UInt8::from_bits_le(&bits)
                })
                .collect();
            let mut m = vec![dom(DOM_NULLIFIER)];
            for part in [&sk, &rho, &pos_bytes] {
                m.extend(part.iter().cloned());
            }
            let (ns, nb) = hash_pair_var(&m)?;
            bind_pair(&ns, &nb, &nf_pub[i])?;

            sum_in += bytes_to_fp(&amount)?;
        }

        // 5. output records
        let mut sum_out = FpVar::<Fr>::zero();
        for j in 0..N_OUT {
            let n = a.map(|a| &a.w.outputs[j]);
            let ab = n.map(|n| n.amount.to_le_bytes());
            let amount = witness_bytes(&cs, ab.as_ref().map(|b| &b[..]), 8)?;
            let os = witness_bytes(&cs, n.map(|n| &n.owner.0.s[..]), 32)?;
            let ob = witness_bytes(&cs, n.map(|n| &n.owner.0.b[..]), 32)?;
            let rho = witness_bytes(&cs, n.map(|n| &n.rho[..]), 32)?;
            let (rs, rb) = hash_pair_var(&record_preimage(&amount, &os, &ob, &rho))?;
            bind_pair(&rs, &rb, &out_pub[j])?;
            sum_out += bytes_to_fp(&amount)?;
        }

        // 6. balance in the 255-bit field; all terms are below 2^65, so no wrap
        sum_in.enforce_equal(&(sum_out + fee))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_r1cs_std::GR1CSVar;
    use ark_relations::gr1cs::ConstraintSystem;
    use rand::{RngCore, SeedableRng, rngs::StdRng};
    use record::hash_pair;

    fn check(len: usize, pick: impl Fn(&[UInt8<Fr>]) -> Bytes, want: impl Fn(&Pair) -> [u8; 32]) {
        let mut rng = StdRng::seed_from_u64(len as u64);
        let mut m = vec![0u8; len];
        rng.fill_bytes(&mut m);
        let cs = ConstraintSystem::<Fr>::new_ref();
        let v = witness_bytes(&cs, Some(&m), len).unwrap();
        let got: Vec<u8> = pick(&v).iter().map(|b| b.value().unwrap()).collect();
        assert_eq!(got, want(&hash_pair(&m)), "len {len}");
        assert!(cs.is_satisfied().unwrap());
    }

    #[test]
    fn sha256_gadget_matches_hash_pair() {
        for len in [33, 73, 105] {
            check(len, |v| sha256_var(v).unwrap(), |p| p.s);
        }
    }

    #[test]
    fn blake2s_gadget_matches_hash_pair() {
        for len in [33, 73, 105] {
            check(len, |v| blake2s_var(v).unwrap(), |p| p.b);
        }
    }
}
