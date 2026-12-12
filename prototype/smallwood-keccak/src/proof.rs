//! The proof object and its bytes (spec 5.1). Every count comes from the parameter set, never from the bytes.
use crate::decs::DecsOpening;
use crate::error::Reject;
use crate::field::{Ext, I, K, de_i, ser_i};
use crate::layer::LayerMsgs;
use crate::lcs::LcsOpening;
use crate::linearize::LinMsgs;
use crate::merge::MergeMsgs;
use crate::merkle::Digest;
use crate::params::{ParamSet, Proto};
use crate::product::PcMsgs;
use crate::ringswitch::RsMsgs;

#[derive(Clone, Debug, PartialEq)]
pub struct Proof<E: Ext = K> {
    pub root: Digest,
    pub h_r: Digest,
    pub m_out: E,
    pub layers: Vec<LayerMsgs<E>>,
    /// Item 4b: `Some` exactly in the transaction mode.
    pub pc: Option<PcMsgs<E>>,
    pub merge: MergeMsgs<E>,
    pub rs: RsMsgs<E>,
    pub lin: LinMsgs<E>,
    pub q: Vec<E>,
    pub open: LcsOpening,
}

impl<E: Ext> Proof<E> {
    /// The DECS Merkle root (D3a's field name is `root`).
    pub fn decs_root(&self) -> &Digest {
        &self.root
    }
}

fn put_k<E: Ext>(o: &mut Vec<u8>, xs: impl IntoIterator<Item = E>) {
    xs.into_iter().for_each(|x| x.ser(o));
}

fn put_i(o: &mut Vec<u8>, xs: impl IntoIterator<Item = I>) {
    xs.into_iter().for_each(|x| ser_i(x, o));
}

/// Items 1 to 16 of 5.1 (with 4b), in order.
pub fn serialize<E: Ext>(p: &Proof<E>) -> Vec<u8> {
    let mut o = [p.root, p.h_r].concat();
    put_k(&mut o, [p.m_out]);
    for l in &p.layers {
        put_k(&mut o, l.l1.iter().flatten().copied());
        put_k(&mut o, l.vals);
        put_k(&mut o, l.l2.iter().flatten().copied());
    }
    if let Some(pc) = &p.pc {
        put_k(&mut o, pc.rounds.iter().flatten().copied());
        put_k(&mut o, pc.vals);
    }
    put_k(&mut o, p.merge.rounds.iter().flatten().copied());
    o.extend_from_slice(&p.merge.ctrs);
    put_k(&mut o, p.rs.s_hat);
    put_k(&mut o, p.rs.rounds.iter().flatten().copied());
    put_k(&mut o, p.lin.q.iter().copied());
    put_k(&mut o, [p.lin.v]);
    put_k(&mut o, p.q.iter().copied());
    put_i(&mut o, p.open.rows_at_e.iter().flatten().copied());
    put_i(&mut o, p.open.decs.md_at_e.iter().flatten().copied());
    put_i(&mut o, p.open.decs.r_at_s.iter().flatten().copied());
    p.open.decs.tapes.iter().for_each(|t| o.extend_from_slice(t));
    p.open.decs.siblings.iter().for_each(|s| o.extend_from_slice(s));
    o
}

/// Cursor over the input; every read is checked.
pub(crate) struct Rd<'a>(pub &'a [u8]);

impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], Reject> {
        let (a, b) = self.0.split_at_checked(n).ok_or(Reject::Length)?;
        self.0 = b;
        Ok(a)
    }
    pub(crate) fn digest(&mut self) -> Result<Digest, Reject> {
        self.take(32)?.try_into().map_err(|_| Reject::Length)
    }
    fn k<E: Ext>(&mut self) -> Result<E, Reject> {
        E::de(self.take(E::BYTES)?).ok_or(Reject::Length)
    }
    fn i(&mut self) -> Result<I, Reject> {
        de_i(self.take(2)?).ok_or(Reject::Length)
    }
    fn ks<E: Ext, const N: usize>(&mut self) -> Result<[E; N], Reject> {
        let mut out = [E::ZERO; N];
        for x in &mut out {
            *x = self.k()?;
        }
        Ok(out)
    }
    fn kv<E: Ext>(&mut self, n: usize) -> Result<Vec<E>, Reject> {
        (0..n).map(|_| self.k()).collect()
    }
    fn iv(&mut self, n: usize) -> Result<Vec<I>, Reject> {
        (0..n).map(|_| self.i()).collect()
    }
}

/// Items 1 to 15 (4b included in the transaction mode) at K; the rest of `bytes` is item 16. `Err(Reject::Length)` if `bytes` is shorter than the fixed part.
pub fn parse_fixed<'a>(ps: &ParamSet, bytes: &'a [u8]) -> Result<(Proof, &'a [u8]), Reject> {
    parse_fixed_ext(ps, bytes)
}

/// `parse_fixed` over any challenge field. `Err(Length)` unless E is the mode's field; the length gate is the width-aware
/// `ps.fixed_len_checked()`; every read is checked.
pub fn parse_fixed_ext<'a, E: Ext>(ps: &ParamSet, bytes: &'a [u8]) -> Result<(Proof<E>, &'a [u8]), Reject> {
    if !ps.field_ok::<E>() || ps.fixed_len_checked().is_none_or(|n| bytes.len() < n) {
        return Err(Reject::Length);
    }
    let (sh, mut r) = (&ps.shape, Rd(bytes));
    let (root, h_r, m_out) = (r.digest()?, r.digest()?, r.k()?);
    let layers = (0..sh.d)
        .map(|_| {
            Ok(LayerMsgs {
                l1: (0..sh.l_slots()).map(|_| r.ks::<E, 3>()).collect::<Result<_, _>>()?,
                vals: r.ks()?,
                l2: (0..crate::params::LX).map(|_| r.ks::<E, 2>()).collect::<Result<_, _>>()?,
            })
        })
        .collect::<Result<Vec<_>, Reject>>()?;
    let pc = (ps.proto == Proto::Tx)
        .then(|| Ok::<_, Reject>(PcMsgs { rounds: (0..sh.l_p).map(|_| r.ks::<E, 3>()).collect::<Result<_, _>>()?, vals: r.ks()? }))
        .transpose()?;
    let rounds = (0..sh.l_w).map(|_| r.ks::<E, 2>()).collect::<Result<_, _>>()?;
    let ctrs = r.take(sh.l_star as usize)?.to_vec();
    let s_hat = r.ks()?;
    let rs_rounds = (0..sh.l_star).map(|_| r.ks::<E, 2>()).collect::<Result<_, _>>()?;
    let (q1, v) = (r.kv(sh.m)?, r.k()?);
    let q = r.kv(ps.d_q() + 1)?;
    let rows_at_e = (0..ps.s_prime).map(|_| r.iv(ps.n_tot())).collect::<Result<_, _>>()?;
    let md_at_e = (0..ps.s_prime).map(|_| r.iv(ps.eta_decs)).collect::<Result<_, _>>()?;
    let r_at_s = (0..ps.s).map(|_| r.iv(ps.eta_decs)).collect::<Result<_, _>>()?;
    let tapes = (0..ps.s_prime).map(|_| r.take(16)?.try_into().map_err(|_| Reject::Length)).collect::<Result<_, _>>()?;
    let decs = DecsOpening { md_at_e, r_at_s, tapes, siblings: Vec::new() };
    let proof = Proof {
        root,
        h_r,
        m_out,
        layers,
        pc,
        merge: MergeMsgs { rounds, ctrs },
        rs: RsMsgs { s_hat, rounds: rs_rounds },
        lin: LinMsgs { q: q1, v },
        q,
        open: LcsOpening { rows_at_e, decs },
    };
    Ok((proof, r.0))
}
