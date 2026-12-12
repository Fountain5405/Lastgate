pub mod ecdsa;
pub mod u32lib;

pub const fn ceil_div_usize(a: usize, b: usize) -> usize {
    (a + b - 1) / b
}
