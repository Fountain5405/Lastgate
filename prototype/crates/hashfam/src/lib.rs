//! Hash-based proof family: SHA-256 and BLAKE2s-256 gadgets, a Poseidon membership tree and the Plonky2 statement circuit.
pub mod blake2s;
pub mod bytes;
pub mod sha256;
pub mod statement;
pub mod tree;

pub use blake2s::blake2s;
pub use bytes::{ByteT, add_virtual_bytes, constant_bytes, pack_u32_le, set_bytes};
pub use sha256::sha256;
pub use statement::{HashFamily, Rejection};
pub use tree::PoseidonTree;

pub type F = plonky2::field::goldilocks_field::GoldilocksField;
pub const D: usize = 2;
pub type C = plonky2::plonk::config::PoseidonGoldilocksConfig;
pub type Builder = plonky2::plonk::circuit_builder::CircuitBuilder<F, D>;
