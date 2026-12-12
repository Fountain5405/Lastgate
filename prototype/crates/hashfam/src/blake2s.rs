//! BLAKE2s-256 gadget (RFC 7693), unkeyed, message length fixed at build time.
use crate::Builder;
use crate::bytes::*;

const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const SIGMA: [[usize; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];

#[allow(clippy::too_many_arguments)]
fn g(b: &mut Builder, v: &mut [Word; 16], a: usize, bi: usize, c: usize, d: usize, x: &Word, y: &Word) {
    let (xp, yp) = (pack(b, x), pack(b, y));
    let t = [v[a], v[bi]].map(|w| pack(b, &w));
    v[a] = add_mod32(b, &[t[0], t[1], xp]);
    let z = xor(b, &v[d], &v[a]);
    v[d] = rotr(&z, 16);
    let t = [v[c], v[d]].map(|w| pack(b, &w));
    v[c] = add_mod32(b, &t);
    let z = xor(b, &v[bi], &v[c]);
    v[bi] = rotr(&z, 12);
    let t = [v[a], v[bi]].map(|w| pack(b, &w));
    v[a] = add_mod32(b, &[t[0], t[1], yp]);
    let z = xor(b, &v[d], &v[a]);
    v[d] = rotr(&z, 8);
    let t = [v[c], v[d]].map(|w| pack(b, &w));
    v[c] = add_mod32(b, &t);
    let z = xor(b, &v[bi], &v[c]);
    v[bi] = rotr(&z, 7);
}

fn compress(b: &mut Builder, h: &[Word; 8], block: &[ByteT], t: u64, last: bool) -> [Word; 8] {
    let m: Vec<Word> = block.chunks(4).map(word_from_le).collect();
    let consts = [
        IV[4] ^ (t as u32),
        IV[5] ^ ((t >> 32) as u32),
        if last { !IV[6] } else { IV[6] },
        IV[7],
    ];
    let mut v: [Word; 16] = std::array::from_fn(|i| match i {
        0..8 => h[i],
        8..12 => const_word(b, IV[i - 8]),
        _ => const_word(b, consts[i - 12]),
    });
    for s in &SIGMA {
        for (i, (a, bi, c, d)) in [
            (0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
            (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14),
        ]
        .into_iter()
        .enumerate()
        {
            g(b, &mut v, a, bi, c, d, &m[s[2 * i]], &m[s[2 * i + 1]]);
        }
    }
    std::array::from_fn(|i| {
        let x = xor(b, &h[i], &v[i]);
        xor(b, &x, &v[i + 8])
    })
}

pub fn blake2s(b: &mut Builder, msg: &[ByteT]) -> [ByteT; 32] {
    let n = msg.len();
    let blocks = n.div_ceil(64).max(1);
    let mut padded = msg.to_vec();
    padded.extend(constant_bytes(b, &vec![0u8; blocks * 64 - n]));
    // Parameter block: digest length 32, no key, fanout 1, depth 1.
    let mut h: [Word; 8] = std::array::from_fn(|i| const_word(b, if i == 0 { IV[0] ^ 0x0101_0020 } else { IV[i] }));
    for (i, block) in padded.chunks(64).enumerate() {
        let last = i + 1 == blocks;
        let t = if last { n as u64 } else { 64 * (i as u64 + 1) };
        h = compress(b, &h, block, t, last);
    }
    let out: Vec<ByteT> = h.iter().flat_map(word_to_le).collect();
    out.try_into().ok().unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;
    use blake2::Digest;

    const LENS: [usize; 9] = [0, 1, 33, 55, 56, 64, 73, 105, 120];

    fn msg(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i * 7 + 3) as u8).collect()
    }

    #[test]
    fn blake2s_matches_reference() {
        for n in LENS {
            let m = msg(n);
            assert_eq!(digest_in_circuit(blake2s, &m)[..], blake2::Blake2s256::digest(&m)[..], "len {n}");
        }
    }

    #[test]
    fn wrong_digest_does_not_prove() {
        let m = msg(33);
        let mut d: [u8; 32] = blake2::Blake2s256::digest(&m).into();
        d[0] ^= 1;
        assert_forced_digest_fails(blake2s, &m, d);
    }

    #[test]
    fn report_circuit_size_33_bytes() {
        use plonky2::plonk::circuit_data::CircuitConfig;
        let mut b = Builder::new(CircuitConfig::standard_recursion_config());
        let m = add_virtual_bytes(&mut b, 33);
        let out = blake2s(&mut b, &m);
        for x in &out {
            b.register_public_inputs(&x.0.map(|t| t.target));
        }
        let gates = b.num_gates();
        let data = b.build::<crate::C>();
        println!("blake2s 33B: num_gates {gates}, degree_bits {}", data.common.degree_bits());
    }
}
