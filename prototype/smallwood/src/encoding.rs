//! Statement encoding (spec 2.2 to 2.7): witness vector, row matrices, direct constraints.
use crate::field::F;
use crate::params::OMEGA;
use p3_field::{Field, PrimeCharacteristicRing};
use p3_koala_bear::{
    KOALABEAR_POSEIDON2_RC_16_EXTERNAL_FINAL as RCT, KOALABEAR_POSEIDON2_RC_16_EXTERNAL_INITIAL as RCI,
    KOALABEAR_POSEIDON2_RC_16_INTERNAL as RCP,
};
use sidecar::tx;
use std::sync::OnceLock;

const ROWS: usize = 1 << 14;
const Y0: usize = 1430;
const BIT_RANGES: [(usize, usize); 5] = [(24, 120), (656, 752), (1280, 1344), (1360, 1424), (1424, 1430)];

/// Sparse affine form: terms sorted by witness index, no zero coefficients, plus a constant.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Affine {
    pub terms: Vec<(u32, F)>,
    pub c: F,
}

impl Affine {
    pub fn eval(&self, w: &[F]) -> F {
        self.terms.iter().fold(self.c, |a, (i, k)| a + *k * w[*i as usize])
    }
}

fn var(i: usize) -> Affine {
    Affine { terms: vec![(i as u32, F::ONE)], c: F::ZERO }
}

fn konst(c: F) -> Affine {
    Affine { terms: vec![], c }
}

/// sum of k * a, canonical.
fn lin(parts: &[(F, &Affine)]) -> Affine {
    let mut c = F::ZERO;
    let mut t: Vec<(u32, F)> = Vec::new();
    for (k, a) in parts {
        c += *k * a.c;
        t.extend(a.terms.iter().map(|(i, v)| (*i, *k * *v)));
    }
    t.sort_by_key(|x| x.0);
    let mut out: Vec<(u32, F)> = Vec::with_capacity(t.len());
    for (i, v) in t {
        match out.last_mut() {
            Some(l) if l.0 == i => l.1 += v,
            _ => out.push((i, v)),
        }
    }
    out.retain(|x| x.1 != F::ZERO);
    Affine { terms: out, c }
}

fn sum(a: &[&Affine]) -> Affine {
    lin(&a.iter().map(|x| (F::ONE, *x)).collect::<Vec<_>>())
}

const M4: [[u32; 4]; 4] = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]];

fn me_coef(r: usize, c: usize) -> F {
    F::from_u32(M4[r % 4][c % 4] * if r / 4 == c / 4 { 2 } else { 1 })
}

fn me_forms(x: &[Affine]) -> Vec<Affine> {
    (0..16)
        .map(|r| {
            let cs: Vec<F> = (0..16).map(|c| me_coef(r, c)).collect();
            let parts: Vec<(F, &Affine)> = (0..16).map(|c| (cs[c], &x[c])).collect();
            lin(&parts)
        })
        .collect()
}

fn mi_diag() -> [F; 16] {
    let f = F::from_u32;
    let inv = |x: u32| f(x).inverse();
    [
        -f(2), f(1), f(2), inv(2), f(3), f(4), -inv(2), -f(3), -f(4), inv(1 << 8), inv(8),
        inv(1 << 24), -inv(1 << 8), -inv(8), -inv(16), -inv(1 << 24),
    ]
}

/// Symbolic permutation `pi` (spec 2.5) on 16 forms: the 148 S-box input forms and the 16 output forms.
pub fn sym_perm(pi: usize, x: &[Affine]) -> (Vec<Affine>, Vec<Affine>) {
    let y = |g: usize| var(Y0 + 148 * pi + g);
    let v = mi_diag();
    let mut ins = Vec::with_capacity(148);
    let mut st = me_forms(x);
    for rho in 0..4 {
        for e in 0..16 {
            ins.push(lin(&[(F::ONE, &st[e]), (F::ONE, &konst(RCI[rho][e]))]));
        }
        let ys: Vec<Affine> = (0..16).map(|e| y(16 * rho + e)).collect();
        st = me_forms(&ys);
    }
    for k in 0..20 {
        ins.push(lin(&[(F::ONE, &st[0]), (F::ONE, &konst(RCP[k]))]));
        st[0] = y(64 + k);
        let s = sum(&st.iter().collect::<Vec<_>>());
        st = (0..16).map(|j| lin(&[(F::ONE, &s), (v[j], &st[j])])).collect();
    }
    for rho in 0..4 {
        for e in 0..16 {
            ins.push(lin(&[(F::ONE, &st[e]), (F::ONE, &konst(RCT[rho][e]))]));
        }
        let ys: Vec<Affine> = (0..16).map(|e| y(84 + 16 * rho + e)).collect();
        st = me_forms(&ys);
    }
    (ins, st)
}

pub struct Encoding {
    pub a_s: Vec<Affine>,
    pub a_q: Vec<Affine>,
    pub b_q: Vec<Affine>,
    pub e_m: Vec<Affine>,
    /// term lists of the 52 direct constraints (right-hand sides depend on the public values)
    pub direct: Vec<Vec<(u32, F)>>,
}

fn pow2(k: usize) -> F {
    F::from_u32(1 << k)
}

/// sum_k 2^k * var(base + k), k < 16.
fn bits16(base: usize) -> Affine {
    Affine { terms: (0..16).map(|k| ((base + k) as u32, pow2(k))).collect(), c: F::ZERO }
}

fn digest_vars(base: usize) -> Vec<Affine> {
    (0..8).map(|j| var(base + j)).collect()
}

fn cap(t: u32) -> Vec<Affine> {
    let mut v = vec![konst(F::from_u32(t))];
    v.resize(8, Affine::default());
    v
}

fn cat(parts: &[&[Affine]]) -> Vec<Affine> {
    let v: Vec<Affine> = parts.iter().flat_map(|p| p.iter().cloned()).collect();
    assert_eq!(v.len(), 16);
    v
}

fn build() -> Encoding {
    let zeros = |n: usize| vec![Affine::default(); n];
    let mut a_s = vec![Affine::default(); ROWS];
    let mut a_q = a_s.clone();
    let mut b_q = a_s.clone();
    let mut e_m = a_s.clone();
    let mut outs: Vec<Vec<Affine>> = Vec::with_capacity(90);
    let mut run = |x: Vec<Affine>, outs: &mut Vec<Vec<Affine>>| {
        let pi = outs.len();
        let (ins, out) = sym_perm(pi, &x);
        for (g, f) in ins.into_iter().enumerate() {
            a_s[148 * pi + g] = f;
            e_m[148 * pi + g] = var(Y0 + 148 * pi + g);
        }
        outs.push(out);
    };
    let mut sel = Vec::new(); // (row, aQ, bQ, e)
    let amount = |base: usize| -> Vec<Affine> { (0..4).map(|j| bits16(base + 16 * j)).collect() };
    for i in 0..2 {
        let ib = 632 * i;
        let p = 42 * i;
        let (s, r, rho) = (digest_vars(ib), digest_vars(ib + 8), digest_vars(ib + 16));
        let limbs = amount(ib + 24);
        run(cat(&[&s, &cap(1)]), &mut outs);
        let ak = outs[p][..8].to_vec();
        run(cat(&[&ak, &cap(3)]), &mut outs);
        run(cat(&[&r, &outs[p + 1][8..].to_vec()]), &mut outs);
        let ok = outs[p + 2][..8].to_vec();
        run(cat(&[&ok, &cap(4)]), &mut outs);
        run(cat(&[&limbs, &rho[..4], &outs[p + 3][8..].to_vec()]), &mut outs);
        run(cat(&[&rho[4..], &zeros(4), &outs[p + 4][8..].to_vec()]), &mut outs);
        let rec = outs[p + 5][..8].to_vec();
        for k in 0..32 {
            let cur = if k == 0 { rec.clone() } else { outs[p + 5 + k][..8].to_vec() };
            let (mut l, mut rr) = (Vec::new(), Vec::new());
            for j in 0..8 {
                let (sib, d) = (var(ib + 120 + 8 * k + j), var(ib + 376 + 8 * k + j));
                l.push(lin(&[(F::ONE, &cur[j]), (F::ONE, &d)]));
                rr.push(lin(&[(F::ONE, &sib), (-F::ONE, &d)]));
                let row = 13_646 + 256 * i + 8 * k + j;
                sel.push((row, var(ib + 88 + k), lin(&[(F::ONE, &sib), (-F::ONE, &cur[j])]), d));
            }
            run(cat(&[&l, &rr]), &mut outs);
        }
        run(cat(&[&s, &cap(2)]), &mut outs);
        let mk = outs[p + 38][..8].to_vec();
        run(cat(&[&mk, &cap(5)]), &mut outs);
        run(cat(&[&rec, &outs[p + 39][8..].to_vec()]), &mut outs);
        run(cat(&[&[bits16(ib + 88), bits16(ib + 104)], &zeros(6), &outs[p + 40][8..].to_vec()]), &mut outs);
    }
    for i in 0..2 {
        let ob = 1264 + 80 * i;
        let p = 84 + 3 * i;
        let (ok, rho) = (digest_vars(ob), digest_vars(ob + 8));
        run(cat(&[&ok, &cap(4)]), &mut outs);
        run(cat(&[&amount(ob + 16), &rho[..4], &outs[p][8..].to_vec()]), &mut outs);
        run(cat(&[&rho[4..], &zeros(4), &outs[p + 1][8..].to_vec()]), &mut outs);
    }
    assert_eq!(outs.len(), 90);
    let bits = BIT_RANGES.iter().flat_map(|&(a, b)| a..b);
    for (r, b) in bits.enumerate() {
        a_q[13_320 + r] = var(b);
        b_q[13_320 + r] = Affine { terms: vec![(b as u32, F::ONE)], c: -F::ONE };
    }
    for (row, a, b, e) in sel {
        a_q[row] = a;
        b_q[row] = b;
        e_m[row] = e;
    }
    let mut direct = Vec::with_capacity(52);
    let outf = |pi: usize| outs[pi][..8].iter().map(|a| {
            assert!(a.c == F::ZERO, "direct row with a constant");
            a.terms.clone()
        });
    for i in 0..2 {
        direct.extend(outf(42 * i + 37));
        direct.extend(outf(42 * i + 41));
    }
    direct.extend(outf(86));
    direct.extend(outf(89));
    let carry = |j: usize| (var(1424 + 2 * j), var(1425 + 2 * j));
    for j in 0..4 {
        let neg = -F::ONE;
        let mut parts: Vec<(F, Affine)> = vec![
            (F::ONE, bits16(24 + 16 * j)),
            (F::ONE, bits16(656 + 16 * j)),
            (neg, bits16(1280 + 16 * j)),
            (neg, bits16(1360 + 16 * j)),
        ];
        if j >= 1 {
            let (c0, c1) = carry(j - 1);
            parts.push((F::ONE, c0));
            parts.push((F::TWO, c1));
        }
        if j <= 2 {
            let (c0, c1) = carry(j);
            parts.push((-pow2(16), c0));
            parts.push((-pow2(17), c1));
        }
        let refs: Vec<(F, &Affine)> = parts.iter().map(|(k, a)| (*k, a)).collect();
        let row = lin(&refs);
        assert!(row.c == F::ZERO, "direct row with a constant");
        direct.push(row.terms);
    }
    assert_eq!(direct.len(), 52);
    Encoding { a_s, a_q, b_q, e_m, direct }
}

pub fn encoding() -> &'static Encoding {
    static E: OnceLock<Encoding> = OnceLock::new();
    E.get_or_init(build)
}

pub struct Direct {
    pub terms: Vec<(u32, F)>,
    pub rhs: F,
}

pub fn public_words(public: &tx::Public) -> Vec<F> {
    public.to_values()
}

pub fn direct_constraints(public: &tx::Public) -> Vec<Direct> {
    let words = public_words(public);
    let fee = public.fee;
    encoding()
        .direct
        .iter()
        .enumerate()
        .map(|(k, t)| {
            let rhs = if k < 48 {
                // rows read root, nf0, root, nf1, out0, out1 (spec 2.7); words are root, nf0, nf1, out0, out1
                words[if k / 8 == 2 { k - 16 } else if k < 16 { k } else { k - 8 }]
            } else {
                let j = k - 48;
                let fj = F::from_u32(((fee >> (16 * j)) & 0xffff) as u32);
                let mut r = fj;
                if j >= 1 {
                    r += F::TWO;
                }
                if j <= 2 {
                    r -= pow2(17);
                }
                r
            };
            Direct { terms: t.clone(), rhs }
        })
        .collect()
}

fn put_digest(w: &mut [F], base: usize, d: &[F; 8]) {
    w[base..base + 8].copy_from_slice(d);
}

fn put_bits(w: &mut [F], base: usize, v: u64) {
    for j in 0..4 {
        for k in 0..16 {
            w[base + 16 * j + k] = F::from_u32(((v >> (16 * j + k)) & 1) as u32);
        }
    }
}

fn out_vals(w: &[F], pi: usize) -> [F; 16] {
    core::array::from_fn(|j| (0..16).fold(F::ZERO, |a, e| a + me_coef(j, e) * w[Y0 + 148 * pi + 132 + e]))
}

pub fn build_w(public: &tx::Public, witness: &tx::Witness) -> Vec<F> {
    let enc = encoding();
    let mut w = vec![F::ZERO; OMEGA];
    for (i, n) in witness.inputs.iter().enumerate() {
        let ib = 632 * i;
        put_digest(&mut w, ib, &n.s);
        put_digest(&mut w, ib + 8, &n.r);
        put_digest(&mut w, ib + 16, &n.rho);
        put_bits(&mut w, ib + 24, n.v);
        for k in 0..32 {
            w[ib + 88 + k] = F::from_u32((n.index >> k) & 1);
            for j in 0..8 {
                w[ib + 120 + 8 * k + j] = n.path[k][j];
            }
        }
    }
    for (i, o) in witness.outputs.iter().enumerate() {
        let ob = 1264 + 80 * i;
        put_digest(&mut w, ob, &o.ok);
        put_digest(&mut w, ob + 8, &o.rho);
        put_bits(&mut w, ob + 16, o.v);
    }
    let limb = |v: u64, j: usize| ((v >> (16 * j)) & 0xffff) as i64;
    let mut k_prev = 0i64;
    for j in 0..3 {
        let t = limb(witness.inputs[0].v, j) + limb(witness.inputs[1].v, j)
            - limb(witness.outputs[0].v, j)
            - limb(witness.outputs[1].v, j)
            - limb(public.fee, j)
            + k_prev;
        let k = t.div_euclid(1 << 16);
        let enc2 = (k + 2).rem_euclid(4);
        w[1424 + 2 * j] = F::from_u32((enc2 & 1) as u32);
        w[1425 + 2 * j] = F::from_u32((enc2 >> 1) as u32);
        k_prev = enc2 - 2;
    }
    for pi in 0..90 {
        if pi < 84 && pi % 42 >= 6 && pi % 42 < 38 {
            let (i, k) = (pi / 42, pi % 42 - 6);
            let ib = 632 * i;
            let cur = out_vals(&w, pi - 1);
            let bit = w[ib + 88 + k];
            for j in 0..8 {
                w[ib + 376 + 8 * k + j] = bit * (w[ib + 120 + 8 * k + j] - cur[j]);
            }
        }
        for g in 0..148 {
            let v = enc.a_s[148 * pi + g].eval(&w);
            w[Y0 + 148 * pi + g] = v * v * v;
        }
    }
    w
}

pub fn row_vectors(w: &[F]) -> [Vec<F>; 4] {
    let e = encoding();
    [&e.a_s, &e.a_q, &e.b_q, &e.e_m].map(|m| m.iter().map(|a| a.eval(w)).collect())
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failing {
    Row(usize),
    Direct(usize),
}

pub fn first_failing(public: &tx::Public, w: &[F]) -> Option<Failing> {
    let [a_s, a_q, b_q, e] = row_vectors(w);
    for x in 0..ROWS {
        if a_s[x] * a_s[x] * a_s[x] + a_q[x] * b_q[x] != e[x] {
            return Some(Failing::Row(x));
        }
    }
    direct_constraints(public)
        .iter()
        .position(|d| d.terms.iter().fold(F::ZERO, |a, (i, k)| a + *k * w[*i as usize]) != d.rhs)
        .map(Failing::Direct)
}
