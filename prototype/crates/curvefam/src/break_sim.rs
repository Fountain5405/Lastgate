//! This code exists only to model, in tests and demonstrations, an adversary who can forge the curve
//! family's proofs. It works because this prototype's setup keeps the trapdoor; it is not an attack
//! on any deployed system.
use crate::{CurveFamily, Fr, Trapdoor};
use ark_bls12_381::Bls12_381;
use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::{Field, PrimeField};
use ark_groth16::Proof;
use ark_serialize::CanonicalSerialize;
use ark_std::UniformRand;

/// Models an adversary who has broken the curve family: with the setup trapdoor,
/// produces an accepting proof for ANY public statement, true or false.
pub fn forge<R: rand::RngCore + rand::CryptoRng>(
    fam: &CurveFamily,
    td: &Trapdoor,
    st: &record::Statement,
    root: &Fr,
    rng: &mut R,
) -> Vec<u8> {
    let vk = fam.vk();
    let mut ic = vk.gamma_abc_g1[0].into_group();
    for (x, g) in CurveFamily::public_inputs(st, root).iter().zip(vk.gamma_abc_g1.iter().skip(1)) {
        ic += g.mul_bigint(x.into_bigint());
    }
    let (a, b) = (Fr::rand(rng), Fr::rand(rng));
    let delta_inv = td.delta.inverse().expect("nonzero delta");
    let c = vk.alpha_g1.mul_bigint(((a * b - Fr::from(1u64)) * td.beta * delta_inv).into_bigint())
        - ic * (td.gamma * delta_inv);
    let proof = Proof::<Bls12_381> {
        a: vk.alpha_g1.mul_bigint(a.into_bigint()).into_affine(),
        b: vk.beta_g2.mul_bigint(b.into_bigint()).into_affine(),
        c: c.into_affine(),
    };
    let mut out = Vec::new();
    proof.serialize_compressed(&mut out).expect("serialise proof");
    out
}
