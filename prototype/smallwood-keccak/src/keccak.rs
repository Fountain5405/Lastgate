//! Keccak-f[1600] and its offset/left/right decomposition (spec 2.2).
use crate::field::{Ext, eq_table};
use std::sync::OnceLock;

/// Lane x + 5y; state bit 64 L + z is bit z of lane L.
pub type State = [u64; 25];

/// r(x, y) as [x][y], by the algorithm of spec 2.2.
pub fn rho_offsets() -> [[u32; 5]; 5] {
    let mut r = [[0u32; 5]; 5];
    let (mut x, mut y) = (1usize, 0usize);
    for t in 0..24usize {
        r[x][y] = ((t + 1) * (t + 2) / 2 % 64) as u32;
        (x, y) = (y, (2 * x + 3 * y) % 5);
    }
    r
}

/// rc(t): LFSR x^8 + x^6 + x^5 + x^4 + 1.
pub fn rc_bit(t: usize) -> bool {
    let mut r = [false; 8];
    r[0] = true;
    for _ in 0..t % 255 {
        let mut n = [false; 9];
        n[1..].copy_from_slice(&r);
        for i in [0, 4, 5, 6] {
            n[i] ^= n[8];
        }
        r.copy_from_slice(&n[..8]);
    }
    r[0]
}

pub fn round_constants() -> [u64; 24] {
    let mut rc = [0u64; 24];
    for (i, c) in rc.iter_mut().enumerate() {
        for j in 0..7 {
            if rc_bit(j + 7 * i) {
                *c |= 1 << ((1 << j) - 1);
            }
        }
    }
    rc
}

fn rcs() -> &'static [u64; 24] {
    static R: OnceLock<[u64; 24]> = OnceLock::new();
    R.get_or_init(round_constants)
}

fn theta_rho_pi(a: &State) -> State {
    let c: [u64; 5] = std::array::from_fn(|x| (0..5).fold(0, |s, y| s ^ a[x + 5 * y]));
    let rho = rho_offsets();
    let mut b = [0u64; 25];
    for x in 0..5 {
        for y in 0..5 {
            // pi: B[x][y] = rho(theta(A))[x + 3y][x]
            let (sx, sy) = ((x + 3 * y) % 5, x);
            let v = (a[sx + 5 * sy] ^ c[(sx + 4) % 5] ^ c[(sx + 1) % 5].rotate_left(1))
                .rotate_left(rho[sx][sy]);
            b[x + 5 * y] = v;
        }
    }
    b
}

/// One round: iota chi pi rho theta.
pub fn round(a: &mut State, i_r: usize) {
    let b = theta_rho_pi(a);
    for y in 0..5 {
        for x in 0..5 {
            a[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
        }
    }
    a[0] ^= rcs()[i_r];
}

pub fn f1600(a: &mut State) {
    for i in 0..24 {
        round(a, i);
    }
}

/// Z0_r: r rounds from the zero state, r = 0..24.
pub fn z0() -> &'static [State; 25] {
    static Z: OnceLock<[State; 25]> = OnceLock::new();
    Z.get_or_init(|| {
        let mut z = [[0u64; 25]; 25];
        for r in 0..24 {
            let mut a = z[r];
            round(&mut a, r);
            z[r + 1] = a;
        }
        z
    })
}

pub fn to_bits(a: &State) -> Vec<bool> {
    (0..1600).map(|j| a[j / 64] >> (j % 64) & 1 == 1).collect()
}

pub fn from_bits(b: &[bool]) -> State {
    assert_eq!(b.len(), 1600);
    let mut a = [0u64; 25];
    for (j, &v) in b.iter().enumerate() {
        a[j / 64] |= (v as u64) << (j % 64);
    }
    a
}

/// pi rho theta on 1600 bits.
pub fn lmap(s: &[bool]) -> Vec<bool> {
    to_bits(&theta_rho_pi(&from_bits(s)))
}

/// Sh_q(64(x + 5y) + z) = 64((x + q mod 5) + 5y) + z.
pub fn sh(q: usize, j: usize) -> usize {
    assert!(j < 1600);
    let (l, z) = (j / 64, j % 64);
    let (x, y) = (l % 5, l / 5);
    64 * ((x + q) % 5 + 5 * y) + z
}

pub struct Sparse {
    pub rows: Vec<Vec<u16>>,
}

pub struct Matrices {
    pub off: Sparse,
    pub left: Sparse,
    pub right: Sparse,
}

pub fn matrices() -> &'static Matrices {
    static M: OnceLock<Matrices> = OnceLock::new();
    M.get_or_init(|| {
        let mut off = vec![Vec::new(); 2048];
        for jp in 0..1600 {
            let mut e = vec![false; 1600];
            e[jp] = true;
            for (j, _) in lmap(&e).into_iter().enumerate().filter(|&(_, v)| v) {
                off[j].push(jp as u16);
            }
        }
        let shifted = |q| Sparse {
            rows: (0..2048).map(|j| if j < 1600 { off[sh(q, j)].clone() } else { Vec::new() }).collect(),
        };
        Matrices { left: shifted(1), right: shifted(2), off: Sparse { rows: off } }
    })
}

fn apply(m: &Sparse, s: &[bool]) -> Vec<bool> {
    m.rows.iter().map(|r| r.iter().fold(false, |a, &c| a ^ s[c as usize])).collect()
}

/// 2048 -> 2048: c + A_off s + (1 + A_left s)(A_right s).
pub fn round_decomposed(s: &[bool], i_r: usize) -> Vec<bool> {
    assert_eq!(s.len(), 2048);
    let m = matrices();
    let (off, left, right) = (apply(&m.off, s), apply(&m.left, s), apply(&m.right, s));
    let rc = rcs()[i_r];
    (0..2048)
        .map(|j| {
            let c = j < 64 && rc >> j & 1 == 1;
            c ^ off[j] ^ (!left[j] & right[j])
        })
        .collect()
}

/// y -> Atilde(rx, y), y < 2048, for off, left, right.
pub fn a_tilde_tables<E: Ext>(rx: &[E]) -> [Vec<E>; 3] {
    let ex = eq_table(rx);
    let m = matrices();
    [&m.off, &m.left, &m.right].map(|s| {
        let mut t = vec![E::ZERO; 2048];
        for (x, row) in s.rows.iter().enumerate() {
            for &y in row {
                t[y as usize] = t[y as usize] + ex[x];
            }
        }
        t
    })
}

pub fn a_tilde_eval<E: Ext>(m: &Sparse, rx: &[E], ry: &[E]) -> E {
    let (ex, ey) = (eq_table(rx), eq_table(ry));
    let mut sum = E::ZERO;
    for (x, row) in m.rows.iter().enumerate() {
        for &y in row {
            sum = sum + ex[x] * ey[y as usize];
        }
    }
    sum
}
