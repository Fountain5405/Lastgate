//! Masked sum-check in characteristic 2 on affine forms (spec 3.6, 1.5).
use crate::error::Reject;
use crate::field::{Ext, K, lagrange_at};

/// c + sum coeff * t[idx]; idx sorted, no zero coefficient.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Form<E: Ext = K> {
    pub c: E,
    pub terms: Vec<(u32, E)>,
}

impl<E: Ext> Form<E> {
    pub fn constant(c: E) -> Form<E> {
        Form { c, terms: Vec::new() }
    }

    pub fn masked(m: E, idx: u32) -> Form<E> {
        Form { c: m, terms: vec![(idx, E::ONE)] }
    }

    pub fn add(&self, o: &Form<E>) -> Form<E> {
        let (mut terms, mut a, mut b) = (Vec::new(), self.terms.iter().peekable(), o.terms.iter().peekable());
        while let (Some(&&(i, x)), Some(&&(j, y))) = (a.peek(), b.peek()) {
            let (idx, v) = if i < j {
                a.next();
                (i, x)
            } else if j < i {
                b.next();
                (j, y)
            } else {
                a.next();
                b.next();
                (i, x + y)
            };
            if v != E::ZERO {
                terms.push((idx, v));
            }
        }
        terms.extend(a.chain(b).copied());
        Form { c: self.c + o.c, terms }
    }

    pub fn scale(&self, k: E) -> Form<E> {
        if k == E::ZERO {
            return Form::default();
        }
        Form { c: self.c * k, terms: self.terms.iter().map(|&(i, x)| (i, x * k)).collect() }
    }

    pub fn eval(&self, t: &[E]) -> E {
        self.terms.iter().fold(self.c, |a, &(i, x)| a + x * t[i as usize])
    }
}

/// Hands out distinct trace indices 0, 1, 2, ...
#[derive(Clone, Debug, Default)]
pub struct TraceAlloc {
    next: u32,
}

impl TraceAlloc {
    pub fn take(&mut self) -> u32 {
        self.next += 1;
        self.next - 1
    }

    pub fn used(&self) -> usize {
        self.next as usize
    }
}

/// elem(0..3), not the integers 2 and 3.
pub const NODES: [K; 4] = [K(0), K(1), K(2), K(3)];

pub fn nodes<E: Ext>() -> [E; 4] {
    std::array::from_fn(|j| E::elem(j as u128))
}

#[derive(Debug)]
pub struct Restart;

pub struct ProverOut<E: Ext = K> {
    pub msgs: Vec<Vec<E>>,
    pub r: Vec<E>,
    pub folded: Vec<E>,
}

/// Round i binds variable i (least significant first); sends g_i(elem(j)) + t[alloc.take()], j = 1..=degree; `next(i, msgs_i)` absorbs and returns r_i.
pub fn prove_masked<E: Ext>(
    mut tables: Vec<Vec<E>>,
    degree: usize,
    combine: &dyn Fn(&[E]) -> E,
    t: &[E],
    alloc: &mut TraceAlloc,
    next: &mut dyn FnMut(usize, &[E]) -> Result<E, Restart>,
) -> Result<ProverOut<E>, Restart> {
    let ell = tables[0].len().trailing_zeros() as usize;
    let nd = nodes::<E>();
    let (mut msgs, mut r) = (Vec::new(), Vec::new());
    for i in 0..ell {
        let half = tables[0].len() / 2;
        let mut sums = vec![E::ZERO; degree];
        for b in 0..half {
            for (j, s) in sums.iter_mut().enumerate() {
                let x = nd[j + 1];
                let v: Vec<E> = tables.iter().map(|tb| tb[2 * b] + x * (tb[2 * b] + tb[2 * b + 1])).collect();
                *s = *s + combine(&v);
            }
        }
        let m: Vec<E> = sums.into_iter().map(|s| s + t[alloc.take() as usize]).collect();
        let ri = next(i, &m)?;
        for tb in tables.iter_mut() {
            *tb = (0..half).map(|b| tb[2 * b] + ri * (tb[2 * b] + tb[2 * b + 1])).collect();
        }
        msgs.push(m);
        r.push(ri);
    }
    Ok(ProverOut { msgs, r, folded: tables.iter().map(|tb| tb[0]).collect() })
}

/// Returns (r, chat_ell); Err(Reject::Length) on a wrong message shape.
pub fn verify_masked<E: Ext>(
    claim: &Form<E>,
    degree: usize,
    rounds: usize,
    msgs: &[Vec<E>],
    alloc: &mut TraceAlloc,
    next: &mut dyn FnMut(usize, &[E]) -> Result<E, Reject>,
) -> Result<(Vec<E>, Form<E>), Reject> {
    if msgs.len() != rounds || msgs.iter().any(|m| m.len() != degree) {
        return Err(Reject::Length);
    }
    let (mut chat, mut r) = (claim.clone(), Vec::new());
    for (i, m) in msgs.iter().enumerate() {
        let mut g = vec![Form::default()];
        g.extend(m.iter().map(|&x| Form::masked(x, alloc.take())));
        g[0] = chat.add(&g[1]);
        let ri = next(i, m)?;
        let lag = lagrange_at(&nodes::<E>()[..=degree], ri);
        chat = g.iter().zip(&lag).fold(Form::default(), |a, (f, &l)| a.add(&f.scale(l)));
        r.push(ri);
    }
    Ok((r, chat))
}
