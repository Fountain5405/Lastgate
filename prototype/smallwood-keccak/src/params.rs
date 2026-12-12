//! Parameter rules R1/R2, shape counts and the size formula (spec 1.2-1.4, 2.6, 5, 6.1, Appendix A).
use num_bigint::BigUint;
use crate::field::Ext;
use std::collections::HashMap;
use std::sync::{LazyLock, Mutex};

pub const LX: u32 = 11;
/// Merge rounds 1..4: the bits of v in y = 16x + v.
pub const IOTA: u32 = 4;
pub const HEAD: usize = IOTA as usize;
pub const SLOT_X: usize = 1 << LX;
/// D3a only: [K : I] and n_M at GF(2^128); D3b reads them from `Proto::eta` and `ParamSet::n_m` (n_M = 32).
pub const ETA: usize = 8;
pub const N_M: usize = 16;
pub const M_LCS: usize = 4;
pub const PHIS: [usize; 8] = [1, 2, 3, 4, 6, 8, 12, 24];
pub const TABLE1: [(usize, usize, f64); 7] = [
    (1, 12, 18.1),
    (2, 12, 20.7),
    (5, 8, 25.8),
    (10, 6, 31.1),
    (20, 4, 37.9),
    (50, 3, 49.3),
    (100, 2, 63.1),
];

/// Transaction mode (D3b spec 1.2, 2.6): instances, product-table variables, bits of the variable region, rows used.
pub const N_TX: usize = 76;
pub const L_P: u32 = 15;
pub const OMEGA_V: usize = 53_696;
pub const ROWS_USED: usize = 16_578;
pub const TX_LEAVES: [usize; 4] = [512, 1024, 2048, 4096];

const LAM: usize = 128;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Variant {
    ZFree,
    ZCommitted,
}

impl Variant {
    /// PFX byte and INIT word.
    pub fn code(self) -> u8 {
        match self {
            Variant::ZFree => 1,
            Variant::ZCommitted => 2,
        }
    }
}

/// The protocol mode: D3a at GF(2^128), D3a's statement at GF(2^256), or the transaction statement at GF(2^256).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Proto {
    D3a(Variant),
    Plain256(Variant),
    Tx,
}

impl From<Variant> for Proto {
    fn from(v: Variant) -> Proto {
        Proto::D3a(v)
    }
}

impl Proto {
    /// Spec 1.6: `M2P-D3a-v1` + variant code, or `M2P-D3b-v1` + mode byte (0x01 Tx, 0x10 + code plain).
    pub fn pfx(self) -> [u8; 11] {
        let mut p = [0u8; 11];
        let (name, byte): (&[u8; 10], u8) = match self {
            Proto::D3a(v) => (b"M2P-D3a-v1", v.code()),
            Proto::Plain256(v) => (b"M2P-D3b-v1", 0x10 + v.code()),
            Proto::Tx => (b"M2P-D3b-v1", 0x01),
        };
        p[..10].copy_from_slice(name);
        p[10] = byte;
        p
    }
    /// Bytes of a K element.
    pub fn kb(self) -> usize {
        if matches!(self, Proto::D3a(_)) { 16 } else { 32 }
    }
    /// [K : I].
    pub fn eta(self) -> usize {
        self.kb() / 2
    }
    /// Mask bits per v: 2^kappa.
    pub fn mask_bits(self) -> usize {
        8 * self.kb()
    }
    pub fn variant(self) -> Variant {
        match self {
            Proto::D3a(v) | Proto::Plain256(v) => v,
            Proto::Tx => Variant::ZFree,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    pub proto: Proto,
    pub variant: Variant,
    pub n: usize,
    pub phi: usize,
    pub d: usize,
    pub l_g: u32,
    pub l_k: u32,
    pub l_z: u32,
    pub b: usize,
    pub omega_f: usize,
    pub omega_p: usize,
    pub omega_i: usize,
    pub l_star: u32,
    pub l_w: u32,
    pub tau: usize,
    pub tau_prime: usize,
    pub m: usize,
    /// Variables of the product table (0 unless Tx).
    pub l_p: u32,
    pub mask_bits: usize,
}

fn clog2(x: usize) -> u32 {
    if x <= 1 { 0 } else { usize::BITS - (x - 1).leading_zeros() }
}

impl Shape {
    /// D3a's shape.
    pub fn new(variant: Variant, n: usize, phi: usize) -> Shape {
        Shape::of(Proto::D3a(variant), n, phi)
    }

    /// Appendix A `shape_d3a` / `shape_d3b`. `phi` must divide 24 (checked by `ParamSet`); Tx ignores `n` (it is 76).
    pub fn of(proto: Proto, n: usize, phi: usize) -> Shape {
        let tx = proto == Proto::Tx;
        let (variant, n) = (proto.variant(), if tx { N_TX } else { n });
        let d = 24 / phi;
        let l_g = clog2(phi);
        let l_k = clog2(n);
        let l_z = l_g + l_k;
        let b = if tx {
            1600 * (phi - 1)
        } else {
            1344 + 1600 * (phi - 1) + if variant == Variant::ZFree { 0 } else { 1344 }
        };
        let omega_f = if tx { OMEGA_V + n * b } else { n * b };
        let omega_p = omega_f / 16;
        let mask_bits = proto.mask_bits();
        let omega_i = omega_p + mask_bits;
        let l_star = clog2(omega_i);
        let l_w = IOTA + l_star;
        let l_p = if tx { L_P } else { 0 };
        let per_layer = (3 * (LX + l_z) + 3 + 2 * LX) as usize;
        let prod = if tx { 3 * l_p as usize + 3 } else { 0 };
        let tau = 1 + d * per_layer + prod + 2 * l_w as usize + 2 * l_star as usize;
        let m = if tx { d + 1 } else { d };
        Shape { proto, variant, n, phi, d, l_g, l_k, l_z, b, omega_f, omega_p, omega_i, l_star, l_w, tau, tau_prime: tau + m + 1, m, l_p, mask_bits }
    }

    pub fn l_slots(&self) -> u32 {
        LX + self.l_z
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamError {
    N,
    Phi,
    Leaves,
    S,
    NoSPrime,
    SAboveLimit,
    Domain,
    /// ps != ParamSet::new(its five values), for verify and prove (1.4)
    NotCanonical,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamSet {
    pub proto: Proto,
    pub shape: Shape,
    pub n_leaves: usize,
    pub s: usize,
    pub s_prime: usize,
    pub eta_decs: usize,
    pub omega_lcs: usize,
    pub n_rows: usize,
}

fn comb(n: usize, k: usize) -> BigUint {
    if k > n {
        return BigUint::from(0u32);
    }
    let mut r = BigUint::from(1u32);
    for i in 1..=k {
        r = r * (n - k + i) / i;
    }
    r
}

fn log2_big(x: &BigUint) -> f64 {
    let b = x.bits();
    if b <= 64 {
        let v: u64 = x.try_into().unwrap();
        (v as f64).log2()
    } else {
        let sh = b - 64;
        let v: u64 = (x >> sh).try_into().unwrap();
        (v as f64).log2() + sh as f64
    }
}

/// Rule R1: smallest s' >= 1 with 2s + s' <= N and C(2s+s'-1, s') 2^128 <= C(N, s').
pub fn rule_r1(n_leaves: usize, s: usize) -> Option<usize> {
    let mut sp = 1;
    while 2 * s + sp <= n_leaves {
        if (comb(2 * s + sp - 1, sp) << LAM) <= comb(n_leaves, sp) {
            return Some(sp);
        }
        sp += 1;
    }
    None
}

/// Rule R2: smallest eta_decs with C(N, s+s'+1) 2^128 <= 2^(16 eta_decs).
pub fn rule_r2(n_leaves: usize, s: usize, s_prime: usize) -> usize {
    let c = comb(n_leaves, s + s_prime + 1) << LAM;
    let mut e = 1;
    while (BigUint::from(1u32) << (16 * e)) < c {
        e += 1;
    }
    e
}

type Rules = Option<(usize, usize)>;
/// (N, s) -> (s', eta_decs) of R1 and R2; both read only N and s (R2 also the s' that R1 gives), so these caches change nothing.
static R1R2: LazyLock<Mutex<HashMap<(usize, usize), Rules>>> = LazyLock::new(Default::default);
static AMT: LazyLock<Mutex<HashMap<(usize, usize), f64>>> = LazyLock::new(Default::default);
static TX: LazyLock<Mutex<HashMap<(usize, usize, usize), Result<ParamSet, ParamError>>>> = LazyLock::new(Default::default);
static BEST_TX: LazyLock<Mutex<HashMap<(usize, usize), Result<ParamSet, ParamError>>>> = LazyLock::new(Default::default);

/// Expected number of Merkle digests (5.3), exact rational then rounded to f64.
pub fn amt_expected(n_leaves: usize, s_prime: usize) -> f64 {
    if let Some(&v) = AMT.lock().unwrap().get(&(n_leaves, s_prime)) {
        return v;
    }
    let mut num = BigUint::from(0u32);
    let mut m = 1;
    while m < n_leaves {
        num += (comb(n_leaves - m, s_prime) - comb(n_leaves - 2 * m, s_prime)) * (n_leaves / m);
        m *= 2;
    }
    let den = comb(n_leaves, s_prime);
    let scaled: u128 = ((num << 60usize) / den).try_into().unwrap();
    let v = scaled as f64 / (1u64 << 60) as f64;
    AMT.lock().unwrap().insert((n_leaves, s_prime), v);
    v
}

/// Worst-case number of Merkle digests for 2^log_n leaves and s' opened (5.3 recursion).
pub fn amt_worst(log_n: u32, s_prime: usize) -> usize {
    let k_max = s_prime;
    let mut prev = vec![0usize; k_max + 1]; // h = 0
    for h in 1..=log_n {
        let half = 1usize << (h - 1);
        let mut cur = vec![0usize; k_max + 1];
        for k in 0..=k_max {
            let mut best = 0;
            for a in k.saturating_sub(half)..=k.min(half) {
                let v = if a == 0 || a == k { prev[k] + 1 } else { prev[a] + prev[k - a] };
                best = best.max(v);
            }
            cur[k] = best;
        }
        prev = cur;
    }
    prev[k_max]
}

impl ParamSet {
    fn check_front(proto: Proto, n: usize, phi: usize, n_leaves: usize) -> Result<(), ParamError> {
        if proto == Proto::Tx {
            if !PHIS.contains(&phi) {
                return Err(ParamError::Phi);
            }
            return if TX_LEAVES.contains(&n_leaves) { Ok(()) } else { Err(ParamError::Leaves) };
        }
        if !(1..=1 << 20).contains(&n) {
            return Err(ParamError::N);
        }
        if !PHIS.contains(&phi) {
            return Err(ParamError::Phi);
        }
        if !n_leaves.is_power_of_two() || !(512..=16384).contains(&n_leaves) {
            return Err(ParamError::Leaves);
        }
        Ok(())
    }

    fn build(proto: Proto, n: usize, phi: usize, n_leaves: usize, s: usize, s_prime: usize, eta_decs: usize) -> Result<ParamSet, ParamError> {
        if s > n_leaves - s_prime.min(n_leaves) || s_prime > n_leaves {
            return Err(ParamError::SAboveLimit);
        }
        if n_leaves + s + s_prime > 1 << 16 {
            return Err(ParamError::Domain);
        }
        let shape = Shape::of(proto, n, phi);
        let omega_lcs = shape.omega_i + proto.eta() * shape.tau_prime;
        Ok(ParamSet { proto, shape, n_leaves, s, s_prime, eta_decs, omega_lcs, n_rows: omega_lcs.div_ceil(s) })
    }

    fn with_rules(proto: Proto, n: usize, phi: usize, n_leaves: usize, s: usize) -> Result<ParamSet, ParamError> {
        Self::check_front(proto, n, phi, n_leaves)?;
        if !(1..=1024).contains(&s) {
            return Err(ParamError::S);
        }
        let cached = R1R2.lock().unwrap().get(&(n_leaves, s)).copied();
        let rules = cached.unwrap_or_else(|| {
            let r = rule_r1(n_leaves, s).map(|sp| (sp, rule_r2(n_leaves, s, sp)));
            R1R2.lock().unwrap().insert((n_leaves, s), r);
            r
        });
        let (sp, eta_decs) = rules.ok_or(ParamError::NoSPrime)?;
        Self::build(proto, n, phi, n_leaves, s, sp, eta_decs)
    }

    pub fn new(variant: Variant, n: usize, phi: usize, n_leaves: usize, s: usize) -> Result<ParamSet, ParamError> {
        Self::with_rules(Proto::D3a(variant), n, phi, n_leaves, s)
    }

    /// D3a's statement at GF(2^256); validation as `new`.
    pub fn plain256(variant: Variant, n: usize, phi: usize, n_leaves: usize, s: usize) -> Result<ParamSet, ParamError> {
        Self::with_rules(Proto::Plain256(variant), n, phi, n_leaves, s)
    }

    /// The transaction mode (1.4): n and the variant are fixed.
    pub fn tx(phi: usize, n_leaves: usize, s: usize) -> Result<ParamSet, ParamError> {
        if let Some(r) = TX.lock().unwrap().get(&(phi, n_leaves, s)) {
            return r.clone();
        }
        let r = Self::with_rules(Proto::Tx, N_TX, phi, n_leaves, s);
        if r.is_ok() {
            TX.lock().unwrap().insert((phi, n_leaves, s), r.clone());
        }
        r
    }

    /// Smallest expected length over s in 1..=smax (5.4); smallest s on a tie.
    fn best_of(proto: Proto, n: usize, phi: usize, n_leaves: usize, smax: usize) -> Result<ParamSet, ParamError> {
        Self::check_front(proto, n, phi, n_leaves)?;
        let mut best: Option<(f64, ParamSet)> = None;
        let mut last = ParamError::NoSPrime;
        for s in 1..=smax {
            match if proto == Proto::Tx { Self::tx(phi, n_leaves, s) } else { Self::with_rules(proto, n, phi, n_leaves, s) } {
                Ok(ps) => {
                    let e = ps.expected_len();
                    if best.as_ref().is_none_or(|(be, _)| e < *be) {
                        best = Some((e, ps));
                    }
                }
                Err(e) => last = e,
            }
        }
        best.map(|b| b.1).ok_or(last)
    }

    /// `best_of` over PHIS; first phi on a tie.
    fn best_phi_of(proto: Proto, n: usize, n_leaves: usize, smax: usize) -> Result<ParamSet, ParamError> {
        let mut best: Option<ParamSet> = None;
        for phi in PHIS {
            let ps = Self::best_of(proto, n, phi, n_leaves, smax)?;
            if best.as_ref().is_none_or(|b| ps.expected_len() < b.expected_len()) {
                best = Some(ps);
            }
        }
        Ok(best.unwrap())
    }

    /// Smallest expected length over s in 1..=400 (5.4); smallest s on a tie.
    pub fn best(variant: Variant, n: usize, phi: usize, n_leaves: usize) -> Result<ParamSet, ParamError> {
        Self::best_of(Proto::D3a(variant), n, phi, n_leaves, 400)
    }

    /// `best` over PHIS; first phi on a tie.
    pub fn best_phi(variant: Variant, n: usize, n_leaves: usize) -> Result<ParamSet, ParamError> {
        Self::best_phi_of(Proto::D3a(variant), n, n_leaves, 400)
    }

    /// `best` at GF(2^256), s in 1..=400 (spec 11).
    pub fn best_plain256(variant: Variant, n: usize, phi: usize, n_leaves: usize) -> Result<ParamSet, ParamError> {
        Self::best_of(Proto::Plain256(variant), n, phi, n_leaves, 400)
    }

    pub fn best_phi_plain256(variant: Variant, n: usize, n_leaves: usize) -> Result<ParamSet, ParamError> {
        Self::best_phi_of(Proto::Plain256(variant), n, n_leaves, 400)
    }

    /// s in 1..=1024 (5.4); smallest s on a tie; the optimum is below 1024.
    pub fn best_tx(phi: usize, n_leaves: usize) -> Result<ParamSet, ParamError> {
        if let Some(r) = BEST_TX.lock().unwrap().get(&(phi, n_leaves)) {
            return r.clone();
        }
        let r = Self::best_of(Proto::Tx, N_TX, phi, n_leaves, 1024);
        if let Ok(ps) = &r {
            assert!(ps.s < 1024, "the optimum reaches the search bound");
            BEST_TX.lock().unwrap().insert((phi, n_leaves), r.clone());
        }
        r
    }

    /// The minimum over TX_LEAVES x PHIS; the larger N on a tie (Appendix A).
    pub fn best_tx_global() -> ParamSet {
        let mut best: Option<ParamSet> = None;
        for n_leaves in TX_LEAVES {
            for phi in PHIS {
                let ps = Self::best_tx(phi, n_leaves).expect("the transaction search has a solution");
                if best.as_ref().is_none_or(|b| ps.expected_len() < b.expected_len() || (ps.expected_len() == b.expected_len() && n_leaves > b.n_leaves)) {
                    best = Some(ps);
                }
            }
        }
        best.unwrap()
    }

    /// Forced s' and eta_decs; checks all of 1.4 except R1/R2.
    #[cfg(feature = "test-instruments")]
    #[allow(non_snake_case)]
    pub fn forced_TEST_ONLY(variant: Variant, n: usize, phi: usize, n_leaves: usize, s: usize, s_prime: usize, eta_decs: usize) -> Result<ParamSet, ParamError> {
        Self::check_front(Proto::D3a(variant), n, phi, n_leaves)?;
        if !(1..=1024).contains(&s) {
            return Err(ParamError::S);
        }
        Self::build(Proto::D3a(variant), n, phi, n_leaves, s, s_prime, eta_decs)
    }

    #[cfg(feature = "test-instruments")]
    #[allow(non_snake_case)]
    pub fn forced_tx_TEST_ONLY(phi: usize, n_leaves: usize, s: usize, s_prime: usize, eta_decs: usize) -> Result<ParamSet, ParamError> {
        Self::check_front(Proto::Tx, N_TX, phi, n_leaves)?;
        if !(1..=1024).contains(&s) {
            return Err(ParamError::S);
        }
        Self::build(Proto::Tx, N_TX, phi, n_leaves, s, s_prime, eta_decs)
    }

    /// True when the challenge field E is this mode's field.
    pub fn field_ok<E: Ext>(&self) -> bool {
        E::BYTES == self.proto.kb() && E::ETA == self.eta()
    }

    /// [K : I].
    pub fn eta(&self) -> usize {
        self.proto.eta()
    }
    /// Mask pieces: 2 eta.
    pub fn n_m(&self) -> usize {
        2 * self.eta()
    }
    pub fn variant(&self) -> Variant {
        self.shape.variant
    }
    pub fn log_leaves(&self) -> u32 {
        self.n_leaves.trailing_zeros()
    }
    pub fn d_p(&self) -> usize {
        (self.s + self.s_prime).saturating_sub(1)
    }
    pub fn d_q(&self) -> usize {
        (2 * self.s + self.s_prime).saturating_sub(1)
    }
    pub fn n_tot(&self) -> usize {
        self.n_rows + self.n_m()
    }

    /// Item 1 to 15 of 5.1: (S) without the Merkle term.
    pub fn fixed_len(&self) -> usize {
        let (s, sp, ed) = (self.s, self.s_prime, self.eta_decs);
        64 + self.proto.kb() * (self.shape.tau_prime + 16 + 2 * s + sp)
            + self.shape.l_star as usize
            + 2 * sp * (self.n_rows + self.n_m() + ed)
            + 2 * s * ed
            + 16 * sp
    }
    /// `fixed_len` with checked arithmetic: `None` on overflow (only a hand-built, non-canonical set).
    pub fn fixed_len_checked(&self) -> Option<usize> {
        let (s, sp, ed) = (self.s, self.s_prime, self.eta_decs);
        let a = self.shape.tau_prime.checked_add(16)?.checked_add(s.checked_mul(2)?)?.checked_add(sp)?.checked_mul(self.proto.kb())?;
        let b = self.n_rows.checked_add(self.n_m())?.checked_add(ed)?.checked_mul(sp.checked_mul(2)?)?;
        64usize.checked_add(a)?.checked_add(self.shape.l_star as usize)?.checked_add(b)?.checked_add(s.checked_mul(2)?.checked_mul(ed)?)?.checked_add(sp.checked_mul(16)?)
    }
    pub fn proof_len(&self, a_mt: usize) -> usize {
        self.fixed_len() + 32 * a_mt
    }
    pub fn a_mt_expected(&self) -> f64 {
        amt_expected(self.n_leaves, self.s_prime)
    }
    pub fn a_mt_worst(&self) -> usize {
        amt_worst(self.log_leaves(), self.s_prime)
    }
    pub fn expected_len(&self) -> f64 {
        self.fixed_len() as f64 + 32.0 * self.a_mt_expected()
    }
    pub fn worst_len(&self) -> usize {
        self.proof_len(self.a_mt_worst())
    }
    /// (S) - kb s' - 16 kb - l*, expected a_MT.
    pub fn paper_formula(&self) -> f64 {
        let kb = self.proto.kb();
        self.expected_len() - (kb * self.s_prime + 16 * kb + self.shape.l_star as usize) as f64
    }

    pub fn bits(&self) -> ErrorBits {
        let (n, s, sp) = (self.n_leaves, self.s, self.s_prime);
        let l2 = f64::log2;
        let lk = (8 * self.proto.kb()) as f64;
        let tx = self.proto == Proto::Tx;
        let d3b = !matches!(self.proto, Proto::D3a(_));
        ErrorBits {
            decs: (16 * self.eta_decs) as f64 - log2_big(&comb(n, s + sp + 1)),
            lcs_open: log2_big(&comb(n, sp)) - log2_big(&comb(2 * s + sp - 1, sp)),
            lcs_gamma: lk,
            linearization: lk - l2(2.0 * self.shape.m as f64),
            out_point: lk - l2((LX + self.shape.l_z) as f64),
            level1_round: lk - l2(3.0),
            deg2_round: lk - 1.0,
            batch_alpha: lk,
            merge_gamma: lk,
            ringswitch_batch: lk - l2(self.shape.mask_bits.trailing_zeros() as f64),
            tail_round: d3b.then(|| lk - 9.0),
            l2last_plus_gamma: matches!(self.proto, Proto::Plain256(_)).then(|| lk - l2(3.0)),
            l2last_plus_tau: tx.then(|| lk - l2(2.0 + self.shape.l_p as f64)),
            pc_round: tx.then(|| lk - l2(3.0)),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ErrorBits {
    pub decs: f64,
    pub lcs_open: f64,
    pub lcs_gamma: f64,
    pub linearization: f64,
    pub out_point: f64,
    pub level1_round: f64,
    pub deg2_round: f64,
    pub batch_alpha: f64,
    pub merge_gamma: f64,
    pub ringswitch_batch: f64,
    /// Merge tail round (3.9 predicate), D3b modes only.
    pub tail_round: Option<f64>,
    /// Layer 0's last level-2 challenge with gamma_1, gamma_2 (D3a 6.1 row 8+9, spec 11), Plain256 only.
    pub l2last_plus_gamma: Option<f64>,
    /// Layer 0's last level-2 challenge with tau_P (6.1 row 8+P), Tx only.
    pub l2last_plus_tau: Option<f64>,
    /// Product-check rounds (6.1 row P1), Tx only.
    pub pc_round: Option<f64>,
}

impl ErrorBits {
    pub fn min(&self) -> f64 {
        [
            self.decs, self.lcs_open, self.lcs_gamma, self.linearization, self.out_point,
            self.level1_round, self.deg2_round, self.batch_alpha, self.merge_gamma, self.ringswitch_batch,
        ]
        .into_iter()
        .chain([self.tail_round, self.l2last_plus_gamma, self.l2last_plus_tau, self.pc_round].into_iter().flatten())
        .fold(f64::INFINITY, f64::min)
    }
}
