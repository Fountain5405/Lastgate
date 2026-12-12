//! Fiat-Shamir transcript (spec 4).
use crate::field::{Ext, F, ser_f};
use crate::hash::{TAG_FS_ABSORB, TAG_FS_CHAL, TAG_FS_INIT, h, xof};
use crate::params::{ELL, Lambda, M_LCS, OMEGA, Params, TAU_PRIME};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use std::collections::BTreeSet;
#[cfg(feature = "test-instruments")]
use std::io::Cursor;
use std::io::Read;

/// The 13 label bytes of spec 4.2.
pub mod label {
    pub const ROOT: u8 = 0x01;
    pub const HR: u8 = 0x02;
    pub const SC: u8 = 0x03;
    pub const CLAIMS: u8 = 0x04;
    pub const LIN_Q: u8 = 0x05;
    pub const LIN_V: u8 = 0x06;
    pub const LCS_Q: u8 = 0x07;
    pub const GAMMA: u8 = 0x21;
    pub const ZC: u8 = 0x22;
    pub const SC_R: u8 = 0x23;
    pub const LIN_R: u8 = 0x24;
    pub const LCS_GAMMA: u8 = 0x25;
    pub const OPEN: u8 = 0x26;
}

#[cfg(feature = "test-instruments")]
thread_local! {
    static LOG: std::cell::RefCell<Option<Vec<(u8, Vec<u8>)>>> = const { std::cell::RefCell::new(None) };
}

/// Test instrument: runs `f` and returns its result with (label, first 32 bytes of the stream) of
/// every challenge `Transcript::chal` derived on this thread meanwhile, in order.
#[cfg(feature = "test-instruments")]
pub fn record_challenges<T>(f: impl FnOnce() -> T) -> (T, Vec<(u8, Vec<u8>)>) {
    LOG.with(|l| *l.borrow_mut() = Some(Vec::new()));
    let r = f();
    let log = LOG.with(|l| l.borrow_mut().take()).unwrap_or_default();
    (r, log)
}

#[derive(Clone, PartialEq, Eq)]
pub struct Transcript {
    lambda: Lambda,
    ts: Vec<u8>,
}

impl Transcript {
    /// Spec 4.1 with the fixed counts omega, ell, tau', m_lcs of the statement.
    pub fn init(params: &Params, public: &sidecar::tx::Public) -> Transcript {
        Self::init_raw(
            params,
            &public.to_values(),
            OMEGA as u32,
            ELL as u32,
            TAU_PRIME as u32,
            M_LCS as u32,
        )
    }

    pub fn init_raw(
        params: &Params,
        public_words: &[F],
        omega: u32,
        ell: u32,
        tau_prime: u32,
        m_lcs: u32,
    ) -> Transcript {
        let l = params.lambda;
        let words = [
            l.bits(),
            l.eta() as u32,
            params.n_leaves() as u32,
            params.s as u32,
            params.s_prime as u32,
            params.eta_decs as u32,
            omega,
            ell,
            tau_prime,
            params.n as u32,
            m_lcs,
        ];
        Self::init_words(l, &words, public_words)
    }

    /// The eleven INIT parameters of spec 4.1, in order, then the public words.
    fn init_words(l: Lambda, words: &[u32; 11], public_words: &[F]) -> Transcript {
        let mut d = Vec::new();
        for v in words {
            d.extend_from_slice(&v.to_le_bytes());
        }
        for w in public_words {
            ser_f(*w, &mut d);
        }
        Transcript { lambda: l, ts: h(l, TAG_FS_INIT, &[&d]) }
    }

    /// Test instrument: INIT from the eleven parameter words directly, to change them one at a time.
    #[cfg(feature = "test-instruments")]
    pub fn init_words_for_tests(l: Lambda, words: &[u32; 11], public_words: &[F]) -> Transcript {
        Self::init_words(l, words, public_words)
    }

    pub fn absorb(&mut self, label: u8, data: &[u8]) {
        let len = (data.len() as u32).to_le_bytes();
        self.ts = h(self.lambda, TAG_FS_ABSORB, &[&self.ts, &[label], &len, data]);
    }

    /// Does not change the state.
    pub fn chal(&self, label: u8) -> Stream {
        #[cfg(feature = "test-instruments")]
        LOG.with(|l| {
            if let Some(v) = l.borrow_mut().as_mut() {
                let mut b = vec![0u8; 32];
                xof(self.lambda, TAG_FS_CHAL, &[&self.ts, &[label]]).read_exact(&mut b).expect("xof");
                v.push((label, b));
            }
        });
        Stream { r: Box::new(xof(self.lambda, TAG_FS_CHAL, &[&self.ts, &[label]])) }
    }
}

/// A challenge stream with the sampling rules of spec 4.3.
pub struct Stream {
    r: Box<dyn Read>,
}

impl Stream {
    /// Test hook: a stream over fixed bytes (panics when they run out).
    #[cfg(feature = "test-instruments")]
    pub fn from_bytes(b: Vec<u8>) -> Stream {
        Stream { r: Box::new(Cursor::new(b)) }
    }

    fn word(&mut self) -> u32 {
        let mut b = [0u8; 4];
        self.r.read_exact(&mut b).expect("stream exhausted");
        u32::from_le_bytes(b)
    }

    pub fn f(&mut self) -> F {
        loop {
            let x = self.word() & 0x7fff_ffff;
            if x < F::ORDER_U32 {
                return F::from_u32(x);
            }
        }
    }

    pub fn k<K: Ext>(&mut self) -> K {
        let c: Vec<F> = (0..K::ETA).map(|_| self.f()).collect();
        K::from_coords(&c)
    }

    /// r_lin: draw until the value is not the embedded 1, 2 or 3.
    pub fn k_not_123<K: Ext>(&mut self) -> K {
        loop {
            let x = self.k::<K>();
            if ![1u32, 2, 3].iter().any(|&i| x == K::from_u32(i)) {
                return x;
            }
        }
    }

    /// The set E, sorted: j = word AND (n_leaves - 1), until `count` distinct.
    pub fn leaf_set(&mut self, n_leaves: usize, count: usize) -> Vec<usize> {
        assert!(n_leaves.is_power_of_two() && count <= n_leaves);
        let mut s = BTreeSet::new();
        while s.len() < count {
            s.insert(self.word() as usize & (n_leaves - 1));
        }
        s.into_iter().collect()
    }
}

impl Read for Stream {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        self.r.read(buf)
    }
}
