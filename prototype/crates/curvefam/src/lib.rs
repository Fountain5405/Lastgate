//! Curve family: Pedersen membership tree on Jubjub and the full statement under Groth16 (BLS12-381).
mod circuit;
mod count;
mod tree;
pub mod break_sim;

pub use count::{Breakdown, count_constraints};
pub use tree::PedersenTree;

use ark_bls12_381::{Bls12_381, G1Projective, G2Projective};
use ark_groth16::{Groth16, PreparedVerifyingKey, Proof, ProvingKey, VerifyingKey};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_snark::SNARK;
use ark_std::UniformRand;
use circuit::{Assignment, StatementCircuit};
use ark_ff::PrimeField;
use ark_relations::gr1cs::{ConstraintSynthesizer, ConstraintSystem};
use record::{Family, N_IN, ProveError, Statement, Witness};

pub type Fr = ark_bls12_381::Fr;

#[derive(Clone)]
pub struct Trapdoor {
    pub alpha: Fr,
    pub beta: Fr,
    pub gamma: Fr,
    pub delta: Fr,
}

pub struct CurveFamily {
    depth: usize,
    pk: ProvingKey<Bls12_381>,
    pvk: PreparedVerifyingKey<Bls12_381>,
    num_constraints: usize,
}

impl CurveFamily {
    pub fn setup<R: rand::RngCore + rand::CryptoRng>(depth: usize, rng: &mut R) -> (Self, Trapdoor) {
        let td = Trapdoor {
            alpha: Fr::rand(rng),
            beta: Fr::rand(rng),
            gamma: Fr::rand(rng),
            delta: Fr::rand(rng),
        };
        let (g1, g2) = (G1Projective::rand(rng), G2Projective::rand(rng));
        let num_constraints = count::circuit_constraints(depth);
        let pk = Groth16::<Bls12_381>::generate_parameters_with_qap(
            StatementCircuit { depth, a: None },
            td.alpha, td.beta, td.gamma, td.delta, g1, g2, rng,
        )
        .expect("groth16 setup");
        let pvk = ark_groth16::prepare_verifying_key(&pk.vk);
        (CurveFamily { depth, pk, pvk, num_constraints }, td)
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    pub fn vk(&self) -> &VerifyingKey<Bls12_381> {
        &self.pk.vk
    }

    pub fn num_constraints(&self) -> usize {
        self.num_constraints
    }

    /// Synthesises the statement circuit with NO checks in ordinary code beforehand; a position is
    /// reduced to its low `depth` bits. Returns Ok(None) if every constraint holds, Ok(Some(name)) with
    /// the first unsatisfied constraint's name otherwise, Err on a synthesis error.
    pub fn unsatisfied_constraint(
        depth: usize,
        st: &Statement,
        root: &Fr,
        w: &Witness,
        paths: &[Vec<Fr>; N_IN],
    ) -> Result<Option<String>, String> {
        if paths.iter().any(|p| p.len() != depth) {
            return Err("path length differs from depth".into());
        }
        let circuit = StatementCircuit {
            depth,
            a: Some(Assignment { root: *root, st: st.clone(), w: w.clone(), paths: paths.clone() }),
        };
        let cs = ConstraintSystem::<Fr>::new_ref();
        circuit.generate_constraints(cs.clone()).map_err(|e| e.to_string())?;
        cs.which_is_unsatisfied().map_err(|e| e.to_string())
    }

    /// root; per nullifier s, b (each two elements); per output the same; fee.
    pub fn public_inputs(st: &Statement, root: &Fr) -> Vec<Fr> {
        let mut v = vec![*root];
        for p in st.nullifiers.iter().map(|n| &n.0).chain(st.outputs.iter().map(|o| &o.0)) {
            for d in [&p.s, &p.b] {
                v.push(Fr::from_le_bytes_mod_order(&d[..16]));
                v.push(Fr::from_le_bytes_mod_order(&d[16..]));
            }
        }
        v.push(Fr::from(st.fee));
        v
    }
}

impl Family for CurveFamily {
    type Hash = PedersenTree;
    const ID: &'static str = "curve/groth16-bls12-381";

    fn prove(
        &self,
        st: &Statement,
        root: &Fr,
        w: &Witness,
        paths: &[Vec<Fr>; N_IN],
    ) -> Result<Vec<u8>, ProveError> {
        let d = self.depth;
        let too_big = |p: u64| d < 64 && p >> d != 0;
        if w.inputs.iter().any(|x| too_big(x.position)) || paths.iter().any(|p| p.len() != d) {
            return Err(ProveError::Unsatisfied);
        }
        match Self::unsatisfied_constraint(d, st, root, w, paths) {
            Ok(None) => {}
            _ => return Err(ProveError::Unsatisfied),
        }
        let circuit = StatementCircuit {
            depth: d,
            a: Some(Assignment { root: *root, st: st.clone(), w: w.clone(), paths: paths.clone() }),
        };
        let proof = Groth16::<Bls12_381>::prove(&self.pk, circuit, &mut rand::rngs::OsRng)
            .map_err(|e| ProveError::Backend(e.to_string()))?;
        let mut out = Vec::new();
        proof.serialize_compressed(&mut out).map_err(|e| ProveError::Backend(e.to_string()))?;
        Ok(out)
    }

    fn verify(&self, st: &Statement, root: &Fr, proof: &[u8]) -> bool {
        let mut rd = proof;
        let Ok(p) = Proof::<Bls12_381>::deserialize_compressed(&mut rd) else {
            return false;
        };
        let inputs = Self::public_inputs(st, root);
        rd.is_empty()
            && inputs.len() + 1 == self.pk.vk.gamma_abc_g1.len()
            && Groth16::<Bls12_381>::verify_with_processed_vk(&self.pvk, &inputs, &p).unwrap_or(false)
    }
}
