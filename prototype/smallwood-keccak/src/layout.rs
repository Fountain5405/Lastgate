//! Layout of the layered circuit, witness vector, packing, affine maps and public parts (spec 2.1, 2.3-2.5).
use crate::field::{Ext, I, K, eq_table};
use crate::keccak::{State, round, round_constants, to_bits, z0};
use crate::params::{LX, SLOT_X, Shape, Variant};
use rand::Rng;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Public {
    pub y0: Vec<[u64; 4]>,
    pub y1: Vec<[u64; 4]>,
}

impl Public {
    pub fn n(&self) -> usize {
        self.y0.len()
    }
    /// y0_0 || y1_0 || y0_1 || ..., 32 bytes each, lanes little-endian.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(64 * self.n());
        for (a, b) in self.y0.iter().zip(&self.y1) {
            for lane in a.iter().chain(b) {
                out.extend_from_slice(&lane.to_le_bytes());
            }
        }
        out
    }
}

/// Lanes 4..24 of the input state of each instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    pub x: Vec<[u64; 21]>,
}

pub struct Trace {
    pub states: Vec<[State; 25]>,
}

pub fn statement(y0: &[[u64; 4]], x: &[[u64; 21]]) -> (Public, Witness) {
    assert_eq!(y0.len(), x.len());
    let y1 = y0
        .iter()
        .zip(x)
        .map(|(a, b)| {
            let mut s = [0u64; 25];
            s[..4].copy_from_slice(a);
            s[4..].copy_from_slice(b);
            crate::keccak::f1600(&mut s);
            s[..4].try_into().unwrap()
        })
        .collect();
    (Public { y0: y0.to_vec(), y1 }, Witness { x: x.to_vec() })
}

pub fn random_statement<R: Rng>(n: usize, rng: &mut R) -> (Public, Witness) {
    let y0: Vec<[u64; 4]> = (0..n).map(|_| std::array::from_fn(|_| rng.next_u64())).collect();
    let x: Vec<[u64; 21]> = (0..n).map(|_| std::array::from_fn(|_| rng.next_u64())).collect();
    statement(&y0, &x)
}

pub fn check(public: &Public, w: &Witness) -> bool {
    let n = public.y0.len();
    if public.y1.len() != n || w.x.len() != n {
        return false;
    }
    trace(public, w).states.iter().zip(&public.y1).all(|(st, y1)| st[24][..4] == y1[..])
}

pub fn idx(sh: &Shape, x: usize, g: usize, k: usize) -> usize {
    x + (g << LX) + (k << (LX + sh.l_g))
}

pub fn trace(public: &Public, w: &Witness) -> Trace {
    assert_eq!(public.y0.len(), w.x.len());
    let states = public
        .y0
        .iter()
        .zip(&w.x)
        .map(|(a, b)| {
            let mut out = [[0u64; 25]; 25];
            out[0][..4].copy_from_slice(a);
            out[0][4..].copy_from_slice(b);
            for r in 0..24 {
                let mut s = out[r];
                round(&mut s, r);
                out[r + 1] = s;
            }
            out
        })
        .collect();
    Trace { states }
}

/// V_j on all 2^(11 + l_Z) slots.
pub fn layer_values(sh: &Shape, tr: &Trace, j: usize) -> Vec<bool> {
    assert_eq!(tr.states.len(), sh.n);
    let mut v = vec![false; 1 << sh.l_slots()];
    for k in 0..1usize << sh.l_k {
        for g in 0..sh.phi {
            let r = g * sh.d + j;
            let st = if k < sh.n { &tr.states[k][r] } else { &z0()[r] };
            for (x, b) in to_bits(st).into_iter().enumerate() {
                v[idx(sh, x, g, k)] = b;
            }
        }
    }
    v
}

pub fn round_constant_slots(sh: &Shape, j: usize) -> Vec<bool> {
    let rc = round_constants();
    let mut v = vec![false; 1 << sh.l_slots()];
    for k in 0..1usize << sh.l_k {
        for g in 0..sh.phi {
            for x in 0..64 {
                v[idx(sh, x, g, k)] = rc[g * sh.d + j] >> x & 1 == 1;
            }
        }
    }
    v
}

pub fn sel(sh: &Shape, slot: usize) -> bool {
    let (x, g) = (slot & (SLOT_X - 1), slot >> LX & ((1 << sh.l_g) - 1));
    sh.variant == Variant::ZCommitted || !(g == sh.phi - 1 && (256..1600).contains(&x))
}

/// w = block_0 || ... with block_k = x_k || S_{k,1} || ... || S_{k,phi-1} (|| z_k).
pub fn witness_bits(sh: &Shape, tr: &Trace) -> Vec<bool> {
    assert_eq!(tr.states.len(), sh.n);
    let mut w = Vec::with_capacity(sh.omega_f);
    for st in &tr.states {
        w.extend_from_slice(&to_bits(&st[0])[256..]);
        for g in 1..sh.phi {
            w.extend(to_bits(&st[g * sh.d]));
        }
        if sh.variant == Variant::ZCommitted {
            w.extend_from_slice(&to_bits(&st[24])[256..]);
        }
    }
    w
}

/// Bit x of masks[v] at 16x + v for x < 2^KAPPA, then w from 16 * 2^KAPPA.
pub fn w_star_ext<E: Ext>(sh: &Shape, w: &[bool], masks: &[E; 16]) -> Vec<bool> {
    assert_eq!(w.len(), sh.omega_f);
    let mut ws = vec![false; 1 << sh.l_w];
    for x in 0..1usize << E::KAPPA {
        for (v, m) in masks.iter().enumerate() {
            ws[16 * x + v] = m.bit(x);
        }
    }
    let base = 16 << E::KAPPA;
    ws[base..base + w.len()].copy_from_slice(w);
    ws
}

pub fn w_star(sh: &Shape, w: &[bool], masks: &[u128; 16]) -> Vec<bool> {
    w_star_ext(sh, w, &masks.map(K))
}

pub fn pack(sh: &Shape, w_star: &[bool]) -> Vec<I> {
    assert_eq!(w_star.len(), 1 << sh.l_w);
    (0..sh.omega_i).map(|x| I((0..16).fold(0u16, |a, v| a | (w_star[16 * x + v] as u16) << v))).collect()
}

pub fn unpack(sh: &Shape, packed: &[I]) -> Vec<bool> {
    assert!(packed.len() <= 1 << sh.l_star);
    let mut ws = vec![false; 1 << sh.l_w];
    for (x, e) in packed.iter().enumerate() {
        for v in 0..16 {
            ws[16 * x + v] = e.0 >> v & 1 == 1;
        }
    }
    ws
}

/// (slot, w* position), sorted by slot.
pub struct AffineMaps {
    pub a_in: Vec<(usize, usize)>,
    pub a_out: Vec<(usize, usize)>,
}

pub fn affine_maps(sh: &Shape) -> AffineMaps {
    let committed = sh.variant == Variant::ZCommitted;
    let (mut a_in, mut a_out) = (Vec::new(), Vec::new());
    for k in 0..sh.n {
        let base = 16 * sh.mask_bits + k * sh.b;
        for g in 0..sh.phi {
            for x in 0..1600 {
                let slot = idx(sh, x, g, k);
                if g == 0 {
                    if x >= 256 {
                        a_in.push((slot, base + x - 256));
                    }
                } else {
                    a_in.push((slot, base + 1344 + 1600 * (g - 1) + x));
                }
                if g < sh.phi - 1 {
                    a_out.push((slot, base + 1344 + 1600 * g + x));
                } else if committed && x >= 256 {
                    a_out.push((slot, base + 1344 + 1600 * g + x - 256));
                }
            }
        }
    }
    AffineMaps { a_in, a_out }
}

fn lane_bit(lanes: &[u64], x: usize) -> bool {
    lanes[x / 64] >> (x % 64) & 1 == 1
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    In,
    Out,
}

/// The public one-bits of V_0 (g = 0) and V_D (g = phi - 1) of the instances k < n (spec 2.5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicParts {
    /// Per instance k < n: the x of the public one-bits of V_0 at g = 0.
    pub input: Vec<Vec<u16>>,
    /// Per instance k < n: the x < 256 of the public one-bits at g = phi - 1; `None` when the destination is committed.
    pub output: Vec<Option<Vec<u16>>>,
}

impl PublicParts {
    /// D3a: the bits of y0 and y1.
    pub fn d3a(public: &Public) -> PublicParts {
        let bits = |ys: &[u64; 4]| (0..256).filter(|&x| lane_bit(ys, x)).map(|x| x as u16).collect::<Vec<_>>();
        PublicParts { input: public.y0.iter().map(bits).collect(), output: public.y1.iter().map(|y| Some(bits(y))).collect() }
    }

    /// Per instance the x of the pattern; a duplicate or unsorted x would break the closed form of 2.5.
    fn side(&self, side: Side) -> Vec<Option<&[u16]>> {
        let (v, bound): (Vec<Option<&[u16]>>, u16) = match side {
            Side::In => (self.input.iter().map(|v| Some(v.as_slice())).collect(), 1600),
            Side::Out => (self.output.iter().map(|v| v.as_deref()).collect(), 256),
        };
        for xs in v.iter().flatten() {
            debug_assert!(xs.windows(2).all(|w| w[0] < w[1]) && xs.last().is_none_or(|&x| x < bound), "pattern not sorted, unique and < {bound}");
        }
        v
    }
}

/// (group of the real bits, shift into Z0 for the padding instances).
fn side_g(sh: &Shape, side: Side) -> (usize, usize) {
    match side {
        Side::In => (0, 0),
        Side::Out => (sh.phi - 1, 1),
    }
}

/// b_in or b_out on every slot; the padding instances carry the public Z0 layer (Out: times Sel).
pub fn parts_slots(sh: &Shape, parts: &PublicParts, side: Side) -> Vec<bool> {
    assert_eq!((parts.input.len(), parts.output.len()), (sh.n, sh.n));
    let (g_y, z_shift) = side_g(sh, side);
    let mut v = vec![false; 1 << sh.l_slots()];
    for (k, xs) in parts.side(side).into_iter().enumerate() {
        for &x in xs.unwrap_or_default() {
            v[idx(sh, x as usize, g_y, k)] = true;
        }
    }
    for k in sh.n..1 << sh.l_k {
        for g in 0..sh.phi {
            for (x, b) in to_bits(&z0()[(g + z_shift) * sh.d]).into_iter().enumerate() {
                v[idx(sh, x, g, k)] = b && sel_if_out(sh, z_shift, x, g);
            }
        }
    }
    v
}

fn sel_if_out(sh: &Shape, z_shift: usize, x: usize, g: usize) -> bool {
    z_shift == 0 || sel(sh, idx(sh, x, g, 0))
}

pub fn b_in(sh: &Shape, public: &Public) -> Vec<bool> {
    assert_eq!(public.n(), sh.n);
    parts_slots(sh, &PublicParts::d3a(public), Side::In)
}

pub fn b_out(sh: &Shape, public: &Public) -> Vec<bool> {
    assert_eq!(public.n(), sh.n);
    parts_slots(sh, &PublicParts::d3a(public), Side::Out)
}

fn split<'a, E: Ext>(sh: &Shape, rho: &'a [E]) -> (&'a [E], &'a [E], &'a [E]) {
    assert_eq!(rho.len(), sh.l_slots() as usize);
    let (rx, rest) = rho.split_at(LX as usize);
    let (rg, rk) = rest.split_at(sh.l_g as usize);
    (rx, rg, rk)
}

/// c~_j(rho), spec 2.3.
pub fn c_tilde<E: Ext>(sh: &Shape, j: usize, rho: &[E]) -> E {
    let (rx, rg, _) = split(sh, rho);
    let (ex, eg) = (eq_table(rx), eq_table(rg));
    let rc = round_constants();
    let mut sum = E::ZERO;
    for g in 0..sh.phi {
        let inner = (0..64).filter(|&b| rc[g * sh.d + j] >> b & 1 == 1).fold(E::ZERO, |a, b| a + ex[b]);
        sum = sum + eg[g] * inner;
    }
    sum
}

/// The closed form of 2.5: instances k < n contribute at g = 0 (In) or g = phi - 1 (Out) the eq sums over their
/// patterns; the padding instances (weight 1 + sigma, sigma = sum_{k<n} eq(rk, k)) the public Z0 layer.
pub fn parts_tilde<E: Ext>(sh: &Shape, parts: &PublicParts, side: Side, rho: &[E]) -> E {
    assert_eq!((parts.input.len(), parts.output.len()), (sh.n, sh.n));
    let (g_y, z_shift) = side_g(sh, side);
    let (rx, rg, rk) = split(sh, rho);
    let (ex, eg, ek) = (eq_table(rx), eq_table(rg), eq_table(rk));
    let (mut s, mut real) = (E::ZERO, E::ZERO);
    for (k, xs) in parts.side(side).into_iter().enumerate() {
        s = s + ek[k];
        real = real + ek[k] * xs.unwrap_or_default().iter().fold(E::ZERO, |a, &x| a + ex[x as usize]);
    }
    let mut pad = E::ZERO;
    for g in 0..sh.phi {
        let z = to_bits(&z0()[(g + z_shift) * sh.d]);
        let inner = (0..1600).filter(|&x| z[x] && sel_if_out(sh, z_shift, x, g)).fold(E::ZERO, |a, x| a + ex[x]);
        pad = pad + eg[g] * inner;
    }
    eg[g_y] * real + (E::ONE + s) * pad
}

pub fn b_in_tilde(sh: &Shape, public: &Public, rho: &[K]) -> K {
    assert_eq!(public.n(), sh.n);
    parts_tilde(sh, &PublicParts::d3a(public), Side::In, rho)
}

pub fn b_out_tilde(sh: &Shape, public: &Public, rho: &[K]) -> K {
    assert_eq!(public.n(), sh.n);
    parts_tilde(sh, &PublicParts::d3a(public), Side::Out, rho)
}
