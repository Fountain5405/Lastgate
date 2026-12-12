//! Proof byte layout (spec 5.1): serializer and checked parser. No lengths are stored in the proof.
use crate::field::{Ext, F, de_f, de_k, ser_f, ser_k};
use crate::params::{ELL, Params};
use crate::sumcheck::TraceMsgs;

#[derive(Debug, PartialEq, Eq)]
pub enum Reject {
    EqualMarkers,
    Length,
    Encoding,
    Params,
    Opening,
}

/// Items 1 to 11 of spec 5.1.
pub struct Fixed<K: Ext> {
    pub root: Vec<u8>,
    pub h_r: Vec<u8>,
    pub msgs: TraceMsgs<K>,
    pub q: Vec<K>,
    /// [j in E][i < n_tot]
    pub rows_at_e: Vec<Vec<F>>,
    /// [j in E][k < eta_decs]
    pub md_at_e: Vec<Vec<F>>,
    /// [j in S][k < eta_decs]
    pub r_at_s: Vec<Vec<F>>,
    pub tapes: Vec<Vec<u8>>,
}

/// The K elements of items 3 to 6, in order.
pub fn trace_elems<K: Ext>(m: &TraceMsgs<K>) -> impl Iterator<Item = &K> {
    m.rounds.iter().flatten().chain(&m.claims).chain(&m.q_lin).chain(std::iter::once(&m.v))
}

pub fn ser_ks<K: Ext>(xs: &[K]) -> Vec<u8> {
    let mut b = Vec::new();
    xs.iter().for_each(|x| ser_k(x, &mut b));
    b
}

/// Items 1 to 12 in order; `siblings` is item 12.
pub fn serialize<K: Ext>(f: &Fixed<K>, siblings: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&f.root);
    out.extend_from_slice(&f.h_r);
    trace_elems(&f.msgs).for_each(|x| ser_k(x, &mut out));
    f.q.iter().for_each(|x| ser_k(x, &mut out));
    f.rows_at_e.iter().chain(&f.md_at_e).chain(&f.r_at_s).flatten().for_each(|&x| ser_f(x, &mut out));
    f.tapes.iter().chain(siblings).for_each(|t| out.extend_from_slice(t));
    out
}

struct Cur<'a>(&'a [u8]);

impl<'a> Cur<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], Reject> {
        let (a, b) = self.0.split_at_checked(n).ok_or(Reject::Length)?;
        self.0 = b;
        Ok(a)
    }
    fn bytes(&mut self, n: usize) -> Result<Vec<u8>, Reject> {
        Ok(self.take(n)?.to_vec())
    }
    fn k<K: Ext>(&mut self) -> Result<K, Reject> {
        de_k(self.take(4 * K::ETA)?).ok_or(Reject::Encoding)
    }
    fn ks<K: Ext>(&mut self, n: usize) -> Result<Vec<K>, Reject> {
        (0..n).map(|_| self.k()).collect()
    }
    fn fs(&mut self, n: usize) -> Result<Vec<F>, Reject> {
        (0..n).map(|_| de_f(self.take(4)?).ok_or(Reject::Encoding)).collect()
    }
    fn table(&mut self, rows: usize, cols: usize) -> Result<Vec<Vec<F>>, Reject> {
        (0..rows).map(|_| self.fs(cols)).collect()
    }
}

/// Parses items 1 to 11 for a validated parameter set; returns the rest (item 12).
pub(crate) fn parse_fixed<'a, K: Ext>(params: &Params, b: &'a [u8]) -> Result<(Fixed<K>, &'a [u8]), Reject> {
    if b.len() < params.fixed_len() {
        return Err(Reject::Length);
    }
    let l = params.lambda;
    let mut c = Cur(b);
    let root = c.bytes(l.digest_len())?;
    let h_r = c.bytes(l.digest_len())?;
    let mut rounds = [[K::ZERO; 4]; ELL];
    for r in rounds.iter_mut() {
        *r = [c.k()?, c.k()?, c.k()?, c.k()?];
    }
    let claims = [c.k()?, c.k()?, c.k()?, c.k()?, c.k()?, c.k()?];
    let q_lin = [c.k()?, c.k()?, c.k()?];
    let v = c.k()?;
    let msgs = TraceMsgs { rounds, claims, q_lin, v };
    let q = c.ks(2 * params.s + params.s_prime)?;
    let rows_at_e = c.table(params.s_prime, params.n_tot())?;
    let md_at_e = c.table(params.s_prime, params.eta_decs)?;
    let r_at_s = c.table(params.s, params.eta_decs)?;
    let tapes = (0..params.s_prime).map(|_| c.bytes(l.tape_len())).collect::<Result<_, _>>()?;
    Ok((Fixed { root, h_r, msgs, q, rows_at_e, md_at_e, r_at_s, tapes }, c.0))
}
