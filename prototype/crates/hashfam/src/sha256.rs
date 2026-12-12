//! SHA-256 gadget (FIPS 180-4), message length fixed at build time.
use crate::{Builder, F};
use plonky2::field::types::Field;
use crate::bytes::*;
use plonky2::iop::target::Target;

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

fn compress(b: &mut Builder, h: &[Word; 8], block: &[ByteT]) -> [Word; 8] {
    let mut w: Vec<Word> = block.chunks(4).map(word_from_be).collect();
    for t in 16..64 {
        let (w15, w2) = (w[t - 15], w[t - 2]);
        let s0 = {
            let (a, c) = (rotr(&w15, 7), rotr(&w15, 18));
            let d = shr(b, &w15, 3);
            xor3(b, &a, &c, &d)
        };
        let s1 = {
            let (a, c) = (rotr(&w2, 17), rotr(&w2, 19));
            let d = shr(b, &w2, 10);
            xor3(b, &a, &c, &d)
        };
        let terms: Vec<Target> = [w[t - 16], s0, w[t - 7], s1].iter().map(|x| pack(b, x)).collect();
        w.push(add_mod32(b, &terms));
    }
    let [mut a, mut bb, mut c, mut d, mut e, mut f, mut g, mut hh] = *h;
    for t in 0..64 {
        let s1 = xor3(b, &rotr(&e, 6), &rotr(&e, 11), &rotr(&e, 25));
        let ch = choose(b, &e, &f, &g);
        let s0 = xor3(b, &rotr(&a, 2), &rotr(&a, 13), &rotr(&a, 22));
        let mj = majority(b, &a, &bb, &c);
        let k = b.constant(F::from_canonical_u64(K[t] as u64));
        let mut t1: Vec<Target> = [hh, s1, ch, w[t]].iter().map(|x| pack(b, x)).collect();
        t1.push(k);
        let t1 = add_mod32(b, &t1);
        let t1p = pack(b, &t1);
        let dp = pack(b, &d);
        let (s0p, mjp) = (pack(b, &s0), pack(b, &mj));
        let new_e = add_mod32(b, &[dp, t1p]);
        let new_a = add_mod32(b, &[t1p, s0p, mjp]);
        (hh, g, f, e, d, c, bb, a) = (g, f, e, new_e, c, bb, a, new_a);
    }
    let out = [a, bb, c, d, e, f, g, hh];
    std::array::from_fn(|i| {
        let (x, y) = (pack(b, &h[i]), pack(b, &out[i]));
        add_mod32(b, &[x, y])
    })
}

pub fn sha256(b: &mut Builder, msg: &[ByteT]) -> [ByteT; 32] {
    let n = msg.len();
    let pad_zeros = (119 - n % 64) % 64; // total length = n + 1 + pad_zeros + 8, a multiple of 64
    let mut padded = msg.to_vec();
    let mut tail = vec![0x80u8];
    tail.extend(std::iter::repeat_n(0u8, pad_zeros));
    tail.extend(((n as u64) * 8).to_be_bytes());
    padded.extend(constant_bytes(b, &tail));
    let mut h: [Word; 8] = std::array::from_fn(|i| const_word(b, H0[i]));
    for block in padded.chunks(64) {
        h = compress(b, &h, block);
    }
    let out: Vec<ByteT> = h.iter().flat_map(word_to_be).collect();
    out.try_into().ok().unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::Digest;

    const LENS: [usize; 9] = [0, 1, 33, 55, 56, 64, 73, 105, 120];

    fn msg(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i * 7 + 3) as u8).collect()
    }

    #[test]
    fn sha256_matches_reference() {
        for n in LENS {
            let m = msg(n);
            assert_eq!(digest_in_circuit(sha256, &m)[..], sha2::Sha256::digest(&m)[..], "len {n}");
        }
    }

    #[test]
    fn wrong_digest_does_not_prove() {
        let m = msg(33);
        let mut d: [u8; 32] = sha2::Sha256::digest(&m).into();
        d[0] ^= 1;
        assert_forced_digest_fails(sha256, &m, d);
    }

    #[test]
    fn report_circuit_size_33_bytes() {
        use plonky2::plonk::circuit_data::CircuitConfig;
        let mut b = Builder::new(CircuitConfig::standard_recursion_config());
        let m = add_virtual_bytes(&mut b, 33);
        let out = sha256(&mut b, &m);
        for x in &out {
            b.register_public_inputs(&x.0.map(|t| t.target));
        }
        let gates = b.num_gates();
        let data = b.build::<crate::C>();
        println!("sha256 33B: num_gates {gates}, degree_bits {}", data.common.degree_bits());
    }
}
