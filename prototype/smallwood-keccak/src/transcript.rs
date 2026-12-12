// Adapted from prototype/smallwood/src/transcript.rs (D1, commit be5f685). Changes: spec 4 of D3a:
// 13 INIT words and the `Public` bytes of layout.rs; `Variant` instead of `Lambda`; 32-byte state;
// 26 labels with CHALC(MG_T, ctr); samplers over I and K (2 and 16 bytes little-endian, no rejection);
// `k_not_node` for r_lin; instruments renamed `*_TEST_ONLY`, the recorder also logs CHALC.
//! Fiat-Shamir transcript (spec 4).
use crate::field::{Ext, I, K};
use crate::hash::{TAG_FS_ABSORB, TAG_FS_CHAL, TAG_FS_INIT, h, xof};
use crate::layout::Public;
use crate::params::{L_P, M_LCS, ParamSet, Proto};
use crate::tx_ref::TxPublic;
use std::collections::BTreeSet;
#[cfg(feature = "test-instruments")]
use std::io::Cursor;
use std::io::Read;

/// The 30 label bytes of D3b spec 4.2 (D3a's 26 and the product check's four).
pub mod label {
    pub const ROOT: u8 = 0x01;
    pub const HR: u8 = 0x02;
    pub const OUT: u8 = 0x03;
    pub const L1: u8 = 0x04;
    pub const L1_CLAIMS: u8 = 0x05;
    pub const L2: u8 = 0x06;
    pub const MG: u8 = 0x07;
    pub const RS_S: u8 = 0x08;
    pub const RSC: u8 = 0x09;
    pub const LIN_Q: u8 = 0x0A;
    pub const LIN_V: u8 = 0x0B;
    pub const LCS_Q: u8 = 0x0C;
    pub const MG_CTR: u8 = 0x0D;
    pub const PC: u8 = 0x0E;
    pub const PC_CLAIMS: u8 = 0x0F;
    pub const GAMMA: u8 = 0x21;
    pub const OUT_PT: u8 = 0x22;
    pub const L1_R: u8 = 0x23;
    pub const L2_ALPHA: u8 = 0x24;
    pub const L2_R: u8 = 0x25;
    pub const MERGE_GAMMA: u8 = 0x26;
    pub const MG_R: u8 = 0x27;
    pub const RS_R2: u8 = 0x28;
    pub const RSC_R: u8 = 0x29;
    pub const LIN_R: u8 = 0x2A;
    pub const LCS_GAMMA: u8 = 0x2B;
    pub const OPEN: u8 = 0x2C;
    pub const MG_T: u8 = 0x2D;
    pub const PC_TAU: u8 = 0x2E;
    pub const PC_R: u8 = 0x2F;
}

/// The INIT data of D3b spec 4.1 (transaction mode): 14 u32le words, five digests, the fee, len(msg) and msg.
pub fn init_data_tx(ps: &ParamSet, public: &TxPublic) -> Vec<u8> {
    let sh = &ps.shape;
    let words = [1, sh.n, sh.phi, ps.n_leaves, ps.s, ps.s_prime, ps.eta_decs, sh.l_z as usize, sh.omega_i, sh.l_star as usize, sh.tau_prime, ps.n_rows, M_LCS, L_P as usize];
    let mut d: Vec<u8> = words.iter().flat_map(|w| (*w as u32).to_le_bytes()).collect();
    for x in [&public.tree_root, &public.nf[0], &public.nf[1], &public.out_rec[0], &public.out_rec[1]] {
        d.extend_from_slice(x);
    }
    d.extend_from_slice(&public.fee.to_le_bytes());
    d.extend_from_slice(&(public.msg.len() as u32).to_le_bytes());
    d.extend_from_slice(&public.msg);
    d
}

#[cfg(feature = "test-instruments")]
thread_local! {
    static LOG: std::cell::RefCell<Option<Vec<(u8, [u8; 32])>>> = const { std::cell::RefCell::new(None) };
}

/// Test instrument: runs `f` and returns its result with (label, first 32 bytes of the stream) of
/// every `Transcript::chal` and `Transcript::chalc` derived on this thread meanwhile, in order.
#[cfg(feature = "test-instruments")]
pub fn record_challenges<T>(f: impl FnOnce() -> T) -> (T, Vec<(u8, [u8; 32])>) {
    LOG.with(|l| *l.borrow_mut() = Some(Vec::new()));
    let r = f();
    let log = LOG.with(|l| l.borrow_mut().take()).unwrap_or_default();
    (r, log)
}

/// One transcript operation, as recorded by `record_ops`.
#[cfg(feature = "test-instruments")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    Init { data: Vec<u8> },
    Absorb { label: u8, data: Vec<u8> },
    /// `read`: the bytes the consumer read from the stream (filled in when the stream is dropped).
    Chal { label: u8, ctr: Option<u8>, head: [u8; 32], read: usize },
}

#[cfg(feature = "test-instruments")]
thread_local! {
    static OPS: std::cell::RefCell<Option<Vec<Op>>> = const { std::cell::RefCell::new(None) };
}

#[cfg(feature = "test-instruments")]
fn push_op(op: Op) -> Option<usize> {
    OPS.with(|l| {
        l.borrow_mut().as_mut().map(|v| {
            v.push(op);
            v.len() - 1
        })
    })
}

/// Test instrument: runs `f` and returns its result with every INIT, ABSORB, CHAL and CHALC on this thread, in order.
#[cfg(feature = "test-instruments")]
pub fn record_ops<T>(f: impl FnOnce() -> T) -> (T, Vec<Op>) {
    OPS.with(|l| *l.borrow_mut() = Some(Vec::new()));
    let r = f();
    let log = OPS.with(|l| l.borrow_mut().take()).unwrap_or_default();
    (r, log)
}

/// Test instrument: the head of every `Chal` entry, recomputed from the `Init` and `Absorb` entries alone.
#[cfg(feature = "test-instruments")]
pub fn replay_ops(proto: Proto, ops: &[Op]) -> Vec<[u8; 32]> {
    let mut ts = [0u8; 32];
    let mut heads = Vec::new();
    for op in ops {
        match op {
            Op::Init { data } => ts = h(proto, TAG_FS_INIT, &[data]),
            Op::Absorb { label, data } => ts = h(proto, TAG_FS_ABSORB, &[&ts, &[*label], &(data.len() as u32).to_le_bytes(), data]),
            Op::Chal { label, ctr, .. } => {
                let mut b = [0u8; 32];
                xof(proto, TAG_FS_CHAL, &[&ts, &[*label], ctr.as_slice()]).read_exact(&mut b).expect("xof");
                heads.push(b);
            }
        }
    }
    heads
}

#[derive(Clone)]
pub struct Transcript {
    proto: Proto,
    ts: [u8; 32],
}

impl Transcript {
    /// Spec 4.1: the 13 words, then y0_0 || y1_0 || ... of `public`.
    pub fn init(ps: &ParamSet, public: &Public) -> Transcript {
        let sh = &ps.shape;
        let words = [
            ps.variant().code() as usize,
            sh.n,
            sh.phi,
            ps.n_leaves,
            ps.s,
            ps.s_prime,
            ps.eta_decs,
            sh.l_z as usize,
            sh.omega_i,
            sh.l_star as usize,
            sh.tau_prime,
            ps.n_rows,
            M_LCS,
        ];
        let mut d: Vec<u8> = words.iter().flat_map(|w| (*w as u32).to_le_bytes()).collect();
        d.extend_from_slice(&public.bytes());
        #[cfg(feature = "test-instruments")]
        push_op(Op::Init { data: d.clone() });
        Transcript { proto: ps.proto, ts: h(ps.proto, TAG_FS_INIT, &[&d]) }
    }

    /// Spec 4.1 for the transaction mode; `public.msg` is shorter than 2^32 bytes.
    pub fn init_tx(ps: &ParamSet, public: &TxPublic) -> Transcript {
        let d = init_data_tx(ps, public);
        let ts = h(ps.proto, TAG_FS_INIT, &[&d]);
        #[cfg(feature = "test-instruments")]
        push_op(Op::Init { data: d });
        Transcript { proto: ps.proto, ts }
    }

    pub fn absorb(&mut self, label: u8, data: &[u8]) {
        #[cfg(feature = "test-instruments")]
        push_op(Op::Absorb { label, data: data.to_vec() });
        let len = (data.len() as u32).to_le_bytes();
        self.ts = h(self.proto, TAG_FS_ABSORB, &[&self.ts, &[label], &len, data]);
    }

    fn stream(&self, label: u8, ctr: Option<u8>) -> Stream {
        let c = ctr.as_slice();
        #[cfg(feature = "test-instruments")]
        let idx = {
            let mut b = [0u8; 32];
            xof(self.proto, TAG_FS_CHAL, &[&self.ts, &[label], c]).read_exact(&mut b).expect("xof");
            LOG.with(|l| {
                if let Some(v) = l.borrow_mut().as_mut() {
                    v.push((label, b));
                }
            });
            push_op(Op::Chal { label, ctr, head: b, read: 0 })
        };
        Stream {
            r: Box::new(xof(self.proto, TAG_FS_CHAL, &[&self.ts, &[label], c])),
            #[cfg(feature = "test-instruments")]
            idx,
            #[cfg(feature = "test-instruments")]
            read: 0,
        }
    }

    /// CHAL(label); does not change the state.
    pub fn chal(&self, label: u8) -> Stream {
        self.stream(label, None)
    }

    /// CHALC(MG_T, ctr), the only CHALC of spec 4.1; does not change the state.
    pub fn chalc(&self, ctr: u8) -> Stream {
        self.stream(label::MG_T, Some(ctr))
    }

    pub fn state(&self) -> [u8; 32] {
        self.ts
    }

    /// Test instrument: a transcript with a given state.
    #[cfg(feature = "test-instruments")]
    #[allow(non_snake_case)]
    pub fn from_state_TEST_ONLY(p: impl Into<Proto>, ts: [u8; 32]) -> Transcript {
        Transcript { proto: p.into(), ts }
    }
}

/// A challenge stream with the sampling rules of spec 4.3.
pub struct Stream {
    r: Box<dyn Read>,
    /// Position of this stream's `Op::Chal` in the `record_ops` log, and the bytes read so far.
    #[cfg(feature = "test-instruments")]
    idx: Option<usize>,
    #[cfg(feature = "test-instruments")]
    read: usize,
}

#[cfg(feature = "test-instruments")]
impl Drop for Stream {
    fn drop(&mut self) {
        let (Some(i), n) = (self.idx, self.read) else { return };
        OPS.with(|l| {
            if let Some(Op::Chal { read, .. }) = l.borrow_mut().as_mut().and_then(|v| v.get_mut(i)) {
                *read = n;
            }
        });
    }
}

impl Stream {
    /// Test hook: a stream over fixed bytes (panics when they run out).
    #[cfg(feature = "test-instruments")]
    #[allow(non_snake_case)]
    pub fn from_bytes_TEST_ONLY(b: Vec<u8>) -> Stream {
        Stream { r: Box::new(Cursor::new(b)), idx: None, read: 0 }
    }

    fn take(&mut self, b: &mut [u8]) {
        self.r.read_exact(b).expect("stream exhausted");
        #[cfg(feature = "test-instruments")]
        {
            self.read += b.len();
        }
    }

    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut b = [0u8; N];
        self.take(&mut b);
        b
    }

    pub fn i(&mut self) -> I {
        I(u16::from_le_bytes(self.bytes()))
    }

    pub fn k(&mut self) -> K {
        K(u128::from_le_bytes(self.bytes()))
    }

    pub fn ks(&mut self, count: usize) -> Vec<K> {
        (0..count).map(|_| self.k()).collect()
    }

    pub fn ext<E: Ext>(&mut self) -> E {
        let mut b = vec![0u8; E::BYTES];
        self.take(&mut b);
        E::de(&b).expect("length is BYTES")
    }

    pub fn exts<E: Ext>(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.ext()).collect()
    }

    /// As `k_not_node`, over any E: the first element that is not in {elem(1), ..., elem(m)}.
    pub fn ext_not_node<E: Ext>(&mut self, m: usize) -> E {
        let nodes: Vec<E> = (1..=m as u128).map(E::elem).collect();
        loop {
            let x = self.ext::<E>();
            if !nodes.contains(&x) {
                return x;
            }
        }
    }

    /// r_lin: the first element that is not in {elem(1), ..., elem(m)}.
    pub fn k_not_node(&mut self, m: usize) -> K {
        loop {
            let x = self.k();
            if !(1..=m as u128).contains(&x.0) {
                return x;
            }
        }
    }

    /// The set E, sorted: j = u32le AND (n_leaves - 1), repeats skipped, until `count` distinct.
    pub fn leaf_set(&mut self, n_leaves: usize, count: usize) -> Vec<usize> {
        assert!(n_leaves.is_power_of_two() && count <= n_leaves);
        let mut s = BTreeSet::new();
        while s.len() < count {
            s.insert(u32::from_le_bytes(self.bytes()) as usize & (n_leaves - 1));
        }
        s.into_iter().collect()
    }
}
