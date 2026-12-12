//! Byte and 32-bit word helpers shared by the hash gadgets.
use crate::{Builder, F};
use plonky2::field::types::Field;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};

/// One byte as eight boolean wires, least significant bit first.
#[derive(Clone, Copy)]
pub struct ByteT(pub [BoolTarget; 8]);

pub fn add_virtual_bytes(b: &mut Builder, n: usize) -> Vec<ByteT> {
    (0..n)
        .map(|_| ByteT(std::array::from_fn(|_| b.add_virtual_bool_target_safe())))
        .collect()
}

pub fn constant_bytes(b: &mut Builder, v: &[u8]) -> Vec<ByteT> {
    v.iter()
        .map(|x| ByteT(std::array::from_fn(|i| b.constant_bool((x >> i) & 1 == 1))))
        .collect()
}

pub fn set_bytes(pw: &mut PartialWitness<F>, t: &[ByteT], v: &[u8]) -> anyhow::Result<()> {
    anyhow::ensure!(t.len() == v.len(), "expected {} bytes, got {}", t.len(), v.len());
    for (bt, x) in t.iter().zip(v) {
        for i in 0..8 {
            pw.set_bool_target(bt.0[i], (x >> i) & 1 == 1)?;
        }
    }
    Ok(())
}

/// Packs four bytes, little-endian, into one field element below 2^32.
pub fn pack_u32_le(b: &mut Builder, bytes: &[ByteT]) -> Target {
    assert_eq!(bytes.len(), 4, "pack_u32_le takes exactly four bytes");
    b.le_sum(bytes.iter().flat_map(|x| x.0.iter()))
}

/// A 32-bit word as boolean wires, least significant bit first.
pub(crate) type Word = [BoolTarget; 32];

pub(crate) fn const_word(b: &mut Builder, v: u32) -> Word {
    std::array::from_fn(|i| b.constant_bool((v >> i) & 1 == 1))
}

/// Four bytes, little-endian, as a word (no gates: just rewiring).
pub(crate) fn word_from_le(x: &[ByteT]) -> Word {
    std::array::from_fn(|i| x[i / 8].0[i % 8])
}

/// Four bytes, big-endian, as a word.
pub(crate) fn word_from_be(x: &[ByteT]) -> Word {
    std::array::from_fn(|i| x[3 - i / 8].0[i % 8])
}

pub(crate) fn word_to_le(w: &Word) -> [ByteT; 4] {
    std::array::from_fn(|j| ByteT(std::array::from_fn(|i| w[8 * j + i])))
}

pub(crate) fn word_to_be(w: &Word) -> [ByteT; 4] {
    std::array::from_fn(|j| ByteT(std::array::from_fn(|i| w[8 * (3 - j) + i])))
}

pub(crate) fn rotr(w: &Word, n: usize) -> Word {
    std::array::from_fn(|i| w[(i + n) % 32])
}

pub(crate) fn shr(b: &mut Builder, w: &Word, n: usize) -> Word {
    let f = b._false();
    std::array::from_fn(|i| if i + n < 32 { w[i + n] } else { f })
}

fn xor_bit(b: &mut Builder, x: BoolTarget, y: BoolTarget) -> BoolTarget {
    // x + y - 2xy
    let s = b.add(x.target, y.target);
    BoolTarget::new_unsafe(b.arithmetic(-F::TWO, F::ONE, x.target, y.target, s))
}

pub(crate) fn xor(b: &mut Builder, x: &Word, y: &Word) -> Word {
    std::array::from_fn(|i| xor_bit(b, x[i], y[i]))
}

pub(crate) fn xor3(b: &mut Builder, x: &Word, y: &Word, z: &Word) -> Word {
    let t = xor(b, x, y);
    xor(b, &t, z)
}

/// Bitwise `if e then f else g`.
pub(crate) fn choose(b: &mut Builder, e: &Word, f: &Word, g: &Word) -> Word {
    std::array::from_fn(|i| BoolTarget::new_unsafe(b.select(e[i], f[i].target, g[i].target)))
}

/// Bitwise majority.
pub(crate) fn majority(b: &mut Builder, x: &Word, y: &Word, z: &Word) -> Word {
    std::array::from_fn(|i| {
        let d = xor_bit(b, x[i], y[i]);
        BoolTarget::new_unsafe(b.select(d, z[i].target, x[i].target))
    })
}

pub(crate) fn pack(b: &mut Builder, w: &Word) -> Target {
    b.le_sum(w.iter())
}

/// Sum of up to eight packed terms modulo 2^32 (sum stays below 2^35).
pub(crate) fn add_mod32(b: &mut Builder, terms: &[Target]) -> Word {
    assert!((2..=8).contains(&terms.len()));
    let sum = b.add_many(terms);
    let bits = b.split_le(sum, 35);
    std::array::from_fn(|i| bits[i])
}

/// Test helper: runs `f` in a circuit over private bytes, proves, verifies and reads back the digest.
#[cfg(test)]
pub(crate) fn digest_in_circuit(
    f: fn(&mut Builder, &[ByteT]) -> [ByteT; 32],
    msg: &[u8],
) -> [u8; 32] {
    use plonky2::iop::witness::PartialWitness;
    use plonky2::plonk::circuit_data::CircuitConfig;
    let mut b = Builder::new(CircuitConfig::standard_recursion_config());
    let m = add_virtual_bytes(&mut b, msg.len());
    let out = f(&mut b, &m);
    for x in &out {
        for bit in x.0 {
            b.register_public_input(bit.target);
        }
    }
    let data = b.build::<crate::C>();
    let mut pw = PartialWitness::new();
    set_bytes(&mut pw, &m, msg).unwrap();
    let proof = data.prove(pw).unwrap();
    data.verify(proof.clone()).unwrap();
    let mut d = [0u8; 32];
    for (i, pi) in proof.public_inputs.iter().enumerate() {
        use plonky2::field::types::PrimeField64;
        d[i / 8] |= (pi.to_canonical_u64() as u8) << (i % 8);
    }
    d
}

/// Test helper: a circuit whose output is forced to equal `expected` must not yield a valid proof.
#[cfg(test)]
pub(crate) fn assert_forced_digest_fails(
    f: fn(&mut Builder, &[ByteT]) -> [ByteT; 32],
    msg: &[u8],
    expected: [u8; 32],
) {
    use plonky2::plonk::circuit_data::CircuitConfig;
    let mut b = Builder::new(CircuitConfig::standard_recursion_config());
    let m = add_virtual_bytes(&mut b, msg.len());
    let out = f(&mut b, &m);
    let want = constant_bytes(&mut b, &expected);
    for (o, w) in out.iter().zip(&want) {
        for i in 0..8 {
            b.connect(o.0[i].target, w.0[i].target);
        }
    }
    let data = b.build::<crate::C>();
    let mut pw = PartialWitness::new();
    set_bytes(&mut pw, &m, msg).unwrap();
    // Prover may panic on the conflicting witness, return Err, or yield a proof that fails to verify.
    let ok = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        data.prove(pw).and_then(|p| data.verify(p))
    }));
    assert!(!matches!(ok, Ok(Ok(()))), "a wrong digest must not verify");
}
