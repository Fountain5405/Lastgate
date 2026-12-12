//! Random transaction instances for tests and measurements.
//! (Named `testgen` because `gen` is a reserved keyword in edition 2024.)
use crate::hash::{Digest, F};
use crate::tree::SparseTree;
use crate::tx::*;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use rand::{Rng, RngExt};

fn digest<R: Rng>(rng: &mut R) -> Digest {
    core::array::from_fn(|_| F::from_u32(rng.next_u32() % F::ORDER_U32))
}

pub fn random_tx<R: Rng>(rng: &mut R) -> (Public, Witness) {
    let a = [rng.random::<u64>() >> 2, rng.random::<u64>() >> 2];
    let total = a[0] + a[1];
    let fee = rng.random_range(0..=total);
    let o0 = rng.random_range(0..=total - fee);
    let i0 = rng.next_u32();
    let i1 = loop {
        let i = rng.next_u32();
        if i != i0 { break i; }
    };
    tx_with(a, [o0, total - fee - o0], fee, [i0, i1], rng)
}

pub fn tx_with(amounts_in: [u64; 2], amounts_out: [u64; 2], fee: u64, indices: [u32; 2],
               rng: &mut impl Rng) -> (Public, Witness) {
    let mut inputs = indices.map(|index| InputNote {
        s: digest(rng), r: digest(rng), v: 0, rho: digest(rng), index, path: [[F::ZERO; 8]; 32],
    });
    let mut tree = SparseTree::new();
    for (n, v) in inputs.iter_mut().zip(amounts_in) {
        n.v = v;
        tree.insert(n.index, input_rec(n));
    }
    for _ in 0..3 {
        let i = loop {
            let i = rng.next_u32();
            if !indices.contains(&i) { break i; }
        };
        tree.insert(i, digest(rng));
    }
    for n in inputs.iter_mut() { n.path = tree.path(n.index); }
    let outputs = amounts_out.map(|v| OutputNote { ok: digest(rng), v, rho: digest(rng) });
    let public = Public {
        root: tree.root(),
        nf: [0, 1].map(|i| nf(&mk(&inputs[i].s), &input_rec(&inputs[i]), inputs[i].index)),
        out_rec: [0, 1].map(|i| rec(&outputs[i].ok, outputs[i].v, &outputs[i].rho)),
        fee,
        msg: digest(rng),
    };
    (public, Witness { inputs, outputs })
}
