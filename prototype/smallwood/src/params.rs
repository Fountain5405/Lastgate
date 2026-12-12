//! Parameter sets, rules R1 and R2, sizes and error bits (spec 1, 5, 6.1).
use num_bigint::BigUint;
use std::collections::HashMap;

pub const OMEGA: usize = 14_750;
pub const ELL: usize = 14;
pub const TAU_PRIME: usize = 66;
pub const M_LCS: usize = 58;
/// Caps that keep every size computed from a hand-built set far from overflow (real sets: eta_decs < 300, vec_len = 15,080 or 15,070).
pub const MAX_ETA_DECS: usize = 4096;
pub const MAX_VEC_LEN: usize = 1 << 20;
const P: u32 = 2_130_706_433; // 2^31 - 2^24 + 1

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lambda {
    L128,
    L100,
}

impl Lambda {
    pub fn bits(self) -> u32 {
        match self {
            Lambda::L128 => 128,
            Lambda::L100 => 100,
        }
    }
    pub fn eta(self) -> usize {
        match self {
            Lambda::L128 => 5,
            Lambda::L100 => 4,
        }
    }
    pub fn digest_len(self) -> usize {
        (self.bits() / 4) as usize
    }
    pub fn tape_len(self) -> usize {
        self.bits().div_ceil(8) as usize
    }
    pub fn pfx_byte(self) -> u8 {
        match self {
            Lambda::L128 => 0x80,
            Lambda::L100 => 0x64,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub lambda: Lambda,
    pub log_n: u32,
    pub s: usize,
    pub s_prime: usize,
    pub eta_decs: usize,
    /// omega'
    pub vec_len: usize,
    /// rows
    pub n: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ParamError {
    NotPowerOfTwo,
    LeavesOutOfRange,
    SOutOfRange,
    NoSPrime,
    SPrimeZero,
    EtaDecsZero,
    VecLenZero,
    /// eta_decs > MAX_ETA_DECS
    EtaDecsTooLarge,
    /// vec_len > MAX_VEC_LEN
    VecLenTooLarge,
    /// 2s + s' - 1 >= N
    DegreeTooLarge,
    /// 2s + s' > 1024
    CosetTooLarge,
    /// s > N - s'
    TooFewUnopened,
}

fn comb(n: usize, k: usize) -> BigUint {
    if k > n {
        return BigUint::from(0u32);
    }
    let k = k.min(n - k);
    let mut r = BigUint::from(1u32);
    for i in 1..=k {
        r = r * (n - k + i) / i;
    }
    r
}

fn log2_comb(n: usize, k: usize) -> f64 {
    (1..=k).map(|i| ((n - k + i) as f64 / i as f64).log2()).sum()
}

/// Rule R1: smallest s' >= 1 with C(2s+s'-1, s') * 2^lambda <= C(N, s').
fn rule_r1(lambda: Lambda, n_leaves: usize, s: usize) -> Option<usize> {
    let mut sp = 1;
    while 2 * s + sp - 1 < n_leaves {
        if comb(2 * s + sp - 1, sp) << lambda.bits() <= comb(n_leaves, sp) {
            return Some(sp);
        }
        sp += 1;
    }
    None
}

/// Rule R2: smallest e with C(N, s+s'+1) * 2^lambda <= p^e.
fn rule_r2(lambda: Lambda, n_leaves: usize, s: usize, sp: usize) -> usize {
    let c = comb(n_leaves, s + sp + 1) << lambda.bits();
    let mut pe = BigUint::from(P);
    let mut e = 1;
    while pe < c {
        pe *= P;
        e += 1;
    }
    e
}

fn check_14(n_leaves: usize, s: usize, sp: usize) -> Result<(), ParamError> {
    // 2s + s' - 1 >= N, without overflow (callers ensure sp >= 1)
    let tot = s.saturating_mul(2).saturating_add(sp);
    if tot > n_leaves {
        return Err(ParamError::DegreeTooLarge);
    }
    if tot > 1024 {
        return Err(ParamError::CosetTooLarge);
    }
    if s > n_leaves - sp {
        return Err(ParamError::TooFewUnopened);
    }
    Ok(())
}

fn make(lambda: Lambda, n_leaves: usize, s: usize, sp: usize, ed: usize, vec_len: usize) -> Params {
    Params {
        lambda,
        log_n: n_leaves.trailing_zeros(),
        s,
        s_prime: sp,
        eta_decs: ed,
        vec_len,
        n: vec_len.div_ceil(s),
    }
}

fn expected_amt(n_leaves: usize, sp: usize) -> f64 {
    // sum_l N/2^l * (C(N-2^l, s') - C(N-2^(l+1), s')) / C(N, s'), as fixed point 2^64
    let den = comb(n_leaves, sp);
    let mut tot = BigUint::from(0u32);
    let mut m = 1;
    while m < n_leaves {
        let diff = comb(n_leaves - m, sp) - comb(n_leaves - 2 * m, sp);
        tot += ((diff * (n_leaves / m)) << 64u32) / &den;
        m *= 2;
    }
    u128::try_from(&tot).expect("fits") as f64 / 2f64.powi(64)
}

fn worst(h: u32, k: usize, memo: &mut HashMap<(u32, usize), usize>) -> usize {
    if h == 0 {
        return 0;
    }
    if let Some(&v) = memo.get(&(h, k)) {
        return v;
    }
    let half = 1usize << (h - 1);
    let mut best = 0;
    for a in k.saturating_sub(half)..=k.min(half) {
        let v = if a == 0 || a == k {
            worst(h - 1, k, memo) + 1
        } else {
            worst(h - 1, a, memo) + worst(h - 1, k - a, memo)
        };
        best = best.max(v);
    }
    memo.insert((h, k), best);
    best
}

impl Params {
    /// Real parameter set (spec 1.3, 1.4): s' by R1, eta_decs by R2, vec_len = OMEGA + 66*eta.
    pub fn new(lambda: Lambda, n_leaves: usize, s: usize) -> Result<Params, ParamError> {
        if !n_leaves.is_power_of_two() {
            return Err(ParamError::NotPowerOfTwo);
        }
        if !(1024..=65_536).contains(&n_leaves) {
            return Err(ParamError::LeavesOutOfRange);
        }
        if !(1..=512).contains(&s) {
            return Err(ParamError::SOutOfRange);
        }
        let sp = rule_r1(lambda, n_leaves, s).ok_or(ParamError::NoSPrime)?;
        check_14(n_leaves, s, sp)?;
        let ed = rule_r2(lambda, n_leaves, s, sp);
        Ok(make(lambda, n_leaves, s, sp, ed, OMEGA + TAU_PRIME * lambda.eta()))
    }

    /// The s with the smallest expected size, smallest s on a tie (spec 5.4). Panics if
    /// `n_leaves` is not a valid N.
    pub fn best(lambda: Lambda, n_leaves: usize) -> Params {
        let mut best: Option<(f64, Params)> = None;
        for s in 1..=512 {
            let Ok(p) = Params::new(lambda, n_leaves, s) else { continue };
            let e = p.fixed_len() as f64 + lambda.digest_len() as f64 * p.a_mt_expected();
            if best.as_ref().is_none_or(|(b, _)| e < *b) {
                best = Some((e, p));
            }
        }
        best.expect("no valid s for this N").1
    }

    /// Test-only sets: any s', eta_decs and vector length; still checks spec 1.4.
    pub fn custom(
        lambda: Lambda,
        n_leaves: usize,
        s: usize,
        s_prime: usize,
        eta_decs: usize,
        vec_len: usize,
    ) -> Result<Params, ParamError> {
        if !n_leaves.is_power_of_two() {
            return Err(ParamError::NotPowerOfTwo);
        }
        if !(16..=65_536).contains(&n_leaves) {
            return Err(ParamError::LeavesOutOfRange);
        }
        if !(1..=512).contains(&s) {
            return Err(ParamError::SOutOfRange);
        }
        if s_prime == 0 {
            return Err(ParamError::SPrimeZero);
        }
        if eta_decs == 0 {
            return Err(ParamError::EtaDecsZero);
        }
        if vec_len == 0 {
            return Err(ParamError::VecLenZero);
        }
        if eta_decs > MAX_ETA_DECS {
            return Err(ParamError::EtaDecsTooLarge);
        }
        if vec_len > MAX_VEC_LEN {
            return Err(ParamError::VecLenTooLarge);
        }
        check_14(n_leaves, s, s_prime)?;
        Ok(make(lambda, n_leaves, s, s_prime, eta_decs, vec_len))
    }

    /// Structural validity of a hand-built set: the conditions of `custom`, plus n = ceil(vec_len / s).
    /// Never panics or overflows.
    pub fn validate(&self) -> Result<(), ParamError> {
        if !(4..=16).contains(&self.log_n) {
            return Err(ParamError::LeavesOutOfRange);
        }
        if !(1..=512).contains(&self.s) {
            return Err(ParamError::SOutOfRange);
        }
        if self.s_prime == 0 {
            return Err(ParamError::SPrimeZero);
        }
        if self.eta_decs == 0 {
            return Err(ParamError::EtaDecsZero);
        }
        if self.vec_len == 0 || self.n != self.vec_len.div_ceil(self.s) {
            return Err(ParamError::VecLenZero);
        }
        if self.eta_decs > MAX_ETA_DECS {
            return Err(ParamError::EtaDecsTooLarge);
        }
        if self.vec_len > MAX_VEC_LEN {
            return Err(ParamError::VecLenTooLarge);
        }
        check_14(1 << self.log_n, self.s, self.s_prime)
    }

    pub fn n_leaves(&self) -> usize {
        1 << self.log_n
    }
    pub fn d_p(&self) -> usize {
        self.s + self.s_prime - 1
    }
    pub fn d_q(&self) -> usize {
        2 * self.s + self.s_prime - 1
    }
    pub fn n_tot(&self) -> usize {
        self.n + 2 * self.lambda.eta()
    }

    /// Items 1 to 11 of spec 5.1, with tau' = TAU_PRIME. Saturates instead of overflowing on a hand-built set.
    pub fn fixed_len(&self) -> usize {
        let (eta, sp, s) = (self.lambda.eta(), self.s_prime, self.s);
        let (mul, add) = (usize::saturating_mul, usize::saturating_add);
        [
            mul(2, self.lambda.digest_len()),
            mul(4 * eta, add(add(TAU_PRIME, mul(2, s)), sp)),
            mul(4, mul(sp, add(add(self.n, 2 * eta), self.eta_decs))),
            mul(4, mul(s, self.eta_decs)),
            mul(sp, self.lambda.tape_len()),
        ]
        .into_iter()
        .fold(0, add)
    }

    /// Formula (S). Saturates instead of overflowing.
    pub fn proof_len(&self, a_mt: usize) -> usize {
        self.fixed_len().saturating_add(self.lambda.digest_len().saturating_mul(a_mt))
    }

    /// Spec 5.3, expected number of Merkle digests.
    pub fn a_mt_expected(&self) -> f64 {
        expected_amt(self.n_leaves(), self.s_prime)
    }

    /// Spec 5.3, worst-case number of Merkle digests.
    pub fn a_mt_worst(&self) -> usize {
        worst(self.log_n, self.s_prime, &mut HashMap::new())
    }

    /// Row 7 of spec 6.1: log2 C(N, s') - log2 C(dQ, s').
    pub fn opening_bits(&self) -> f64 {
        log2_comb(self.n_leaves(), self.s_prime) - log2_comb(self.d_q(), self.s_prime)
    }

    /// Row 1 of spec 6.1: eta_decs * log2 p - log2 C(N, s + s' + 1).
    pub fn decs_bits(&self) -> f64 {
        self.eta_decs as f64 * (P as f64).log2()
            - log2_comb(self.n_leaves(), self.s + self.s_prime + 1)
    }
}
