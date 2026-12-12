//! Reference implementation of the statement; see the layout file, sections 1 and 2.
use crate::hash::{Digest, F, TAG_AK, TAG_MK, TAG_NF, TAG_OK, TAG_REC, hs, limbs};
use crate::tree::{DEPTH, root_from_path};
use p3_field::PrimeCharacteristicRing;

#[derive(Clone, Debug)]
pub struct InputNote { pub s: Digest, pub r: Digest, pub v: u64, pub rho: Digest,
                       pub index: u32, pub path: [Digest; DEPTH] }
#[derive(Clone, Debug)]
pub struct OutputNote { pub ok: Digest, pub v: u64, pub rho: Digest }
#[derive(Clone, Debug)]
pub struct Witness { pub inputs: [InputNote; 2], pub outputs: [OutputNote; 2] }
#[derive(Clone, Debug)]
pub struct Public { pub root: Digest, pub nf: [Digest; 2], pub out_rec: [Digest; 2],
                    pub fee: u64, pub msg: Digest }

#[derive(Debug, PartialEq, Eq)]
pub enum Violation { WrongPath(usize), WrongMarker(usize), WrongOutputRecord(usize),
                     Unbalanced, EqualMarkers }

pub fn ak(s: &Digest) -> Digest { hs(TAG_AK, s) }
pub fn mk(s: &Digest) -> Digest { hs(TAG_MK, s) }

pub fn ok(ak: &Digest, r: &Digest) -> Digest {
    let mut m = [F::ZERO; 16];
    m[..8].copy_from_slice(ak);
    m[8..].copy_from_slice(r);
    hs(TAG_OK, &m)
}

pub fn rec(ok: &Digest, v: u64, rho: &Digest) -> Digest {
    let mut m = [F::ZERO; 24];
    m[..8].copy_from_slice(ok);
    m[8..12].copy_from_slice(&limbs(v));
    m[12..20].copy_from_slice(rho);
    hs(TAG_REC, &m)
}

pub fn nf(mk: &Digest, rec: &Digest, index: u32) -> Digest {
    let mut m = [F::ZERO; 24];
    m[..8].copy_from_slice(mk);
    m[8..16].copy_from_slice(rec);
    m[16] = F::from_u32(index & 0xffff);
    m[17] = F::from_u32(index >> 16);
    hs(TAG_NF, &m)
}

pub fn input_rec(n: &InputNote) -> Digest { rec(&ok(&ak(&n.s), &n.r), n.v, &n.rho) }

pub fn check(p: &Public, w: &Witness) -> Result<(), Violation> {
    if p.nf[0] == p.nf[1] { return Err(Violation::EqualMarkers); }
    for (i, n) in w.inputs.iter().enumerate() {
        let r = input_rec(n);
        if root_from_path(&r, n.index, &n.path) != p.root { return Err(Violation::WrongPath(i)); }
        if nf(&mk(&n.s), &r, n.index) != p.nf[i] { return Err(Violation::WrongMarker(i)); }
    }
    for (i, o) in w.outputs.iter().enumerate() {
        if rec(&o.ok, o.v, &o.rho) != p.out_rec[i] { return Err(Violation::WrongOutputRecord(i)); }
    }
    let sum = |a: &[u64; 2]| a[0] as u128 + a[1] as u128;
    let vin = sum(&[w.inputs[0].v, w.inputs[1].v]);
    let vout = sum(&[w.outputs[0].v, w.outputs[1].v]) + p.fee as u128;
    if vin != vout { return Err(Violation::Unbalanced); }
    Ok(())
}

impl Public {
    pub fn to_values(&self) -> Vec<F> {
        let mut v = Vec::with_capacity(52);
        v.extend_from_slice(&self.root);
        v.extend_from_slice(&self.nf[0]);
        v.extend_from_slice(&self.nf[1]);
        v.extend_from_slice(&self.out_rec[0]);
        v.extend_from_slice(&self.out_rec[1]);
        v.extend_from_slice(&limbs(self.fee));
        v.extend_from_slice(&self.msg);
        v
    }
}
