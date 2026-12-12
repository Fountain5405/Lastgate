use p3_field::PrimeCharacteristicRing;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use sidecar::testgen::random_tx;
use sidecar::tx::Public;
use smallwood::encoding::{build_w, row_vectors};
use smallwood::field::{Ext, F, K4, K5};
use smallwood::lcs::Constraint;
use smallwood::sumcheck::{TraceMsgs, ip_constraints, ip_prove};
use smallwood::transcript::{Transcript, label};
use smallwood::{Lambda, Params, TAU_PRIME};

fn rand_f(r: &mut StdRng) -> F {
    F::from_u32(r.next_u32() % 2_000_000_000)
}

fn rand_k<K: Ext>(r: &mut StdRng) -> K {
    let c: Vec<F> = (0..K::ETA).map(|_| rand_f(r)).collect();
    K::from_coords(&c)
}

fn params(l: Lambda) -> Params {
    match l {
        Lambda::L128 => Params::new(l, 4096, 61).unwrap(),
        Lambda::L100 => Params::custom(l, 4096, 61, 26, 24, 14_750 + 66 * 4).unwrap(),
    }
}

fn start(l: Lambda, p: &Public) -> Transcript {
    let mut tr = Transcript::init(&params(l), p);
    tr.absorb(label::ROOT, b"dummy root");
    tr
}

fn commit_vec<K: Ext>(w: &[F], t: &[K]) -> Vec<F> {
    let mut u = w.to_vec();
    for x in t {
        u.extend_from_slice(x.coords());
    }
    u
}

fn holds<K: Ext>(c: &Constraint<K>, u: &[F]) -> bool {
    c.coeffs.iter().fold(K::ZERO, |a, (i, k)| a + *k * K::from(u[*i])) == c.rhs
}

struct Run<K: Ext> {
    msgs: TraceMsgs<K>,
    cons: Vec<Constraint<K>>,
    u: Vec<F>,
}

/// Honest procedure on arbitrary row-source `w`, constraints for `public_for_cons`.
fn run<K: Ext>(l: Lambda, p: &Public, pc: &Public, w: &[F], t: &[K]) -> Run<K> {
    let tr0 = start(l, p);
    let mut tp = tr0.clone();
    let msgs = ip_prove::<K>(&mut tp, &row_vectors(w), t);
    let mut tv = tr0.clone();
    let cons = ip_constraints(&mut tv, &msgs, pc);
    assert!(tp == tv, "transcript states differ");
    Run { msgs, cons, u: commit_vec(w, t) }
}

fn trace<K: Ext>(r: &mut StdRng) -> Vec<K> {
    (0..TAU_PRIME).map(|_| rand_k(r)).collect()
}

fn completeness<K: Ext>(l: Lambda) {
    let mut r = StdRng::seed_from_u64(11);
    for _ in 0..5 {
        let (p, wit) = random_tx(&mut r);
        let w = build_w(&p, &wit);
        let t = trace::<K>(&mut r);
        let run = run::<K>(l, &p, &p, &w, &t);
        assert_eq!(run.cons.len(), 58);
        for (i, c) in run.cons.iter().enumerate() {
            assert!(holds(c, &run.u), "constraint {i}");
            assert!(c.coeffs.iter().all(|(_, k)| *k != K::ZERO));
        }
    }
}

fn broken<K: Ext>(l: Lambda) {
    let mut r = StdRng::seed_from_u64(12);
    let (p, wit) = random_tx(&mut r);
    let w = build_w(&p, &wit);
    let two = F::from_u32(2);
    for (name, pos, set) in [("bit", 24 + 5, Some(two)), ("swap", 632 + 376 + 3, None), ("sbox", 1430 + 77, None)] {
        let mut w2 = w.clone();
        w2[pos] = set.unwrap_or(w[pos] + F::ONE);
        let t = trace::<K>(&mut r);
        let run = run::<K>(l, &p, &p, &w2, &t);
        assert!(run.cons[..6].iter().any(|c| !holds(c, &run.u)), "{name}");
    }
    let mut p2 = p.clone();
    p2.fee += 1;
    let t = trace::<K>(&mut r);
    let run = run::<K>(l, &p, &p2, &w, &t);
    assert!(run.cons[..54].iter().all(|c| holds(c, &run.u)));
    assert!(run.cons[54..58].iter().any(|c| !holds(c, &run.u)));
}

fn tamper<K: Ext>(l: Lambda) {
    let mut r = StdRng::seed_from_u64(13);
    let (p, wit) = random_tx(&mut r);
    let w = build_w(&p, &wit);
    let t = trace::<K>(&mut r);
    let run = run::<K>(l, &p, &p, &w, &t);
    let one = K::ONE;
    for pos in 0..66 {
        let mut m = run.msgs.clone();
        match pos {
            0..56 => m.rounds[pos / 4][pos % 4] += one,
            56..62 => m.claims[pos - 56] += one,
            62..65 => m.q_lin[pos - 62] += one,
            _ => m.v += one,
        }
        let cons = ip_constraints(&mut start(l, &p), &m, &p);
        assert!(cons.iter().any(|c| !holds(c, &run.u)), "position {pos}");
    }
}

fn masked<K: Ext>(l: Lambda) {
    let mut r = StdRng::seed_from_u64(14);
    let (p, wit) = random_tx(&mut r);
    let w = build_w(&p, &wit);
    let flat = |m: &TraceMsgs<K>| -> Vec<K> {
        let mut v: Vec<K> = m.rounds.iter().flatten().copied().collect();
        v.extend(m.claims);
        v.extend(m.q_lin);
        v.push(m.v);
        v
    };
    let a = flat(&run::<K>(l, &p, &p, &w, &trace::<K>(&mut r)).msgs);
    let b = flat(&run::<K>(l, &p, &p, &w, &trace::<K>(&mut r)).msgs);
    assert_eq!(a.len(), 66);
    assert!(a.iter().zip(&b).all(|(x, y)| x != y));
}

#[test]
fn completeness_k5() {
    completeness::<K5>(Lambda::L128);
}
#[test]
fn completeness_k4() {
    completeness::<K4>(Lambda::L100);
}
#[test]
fn broken_k5() {
    broken::<K5>(Lambda::L128);
}
#[test]
fn broken_k4() {
    broken::<K4>(Lambda::L100);
}
#[test]
fn tamper_k5() {
    tamper::<K5>(Lambda::L128);
}
#[test]
fn tamper_k4() {
    tamper::<K4>(Lambda::L100);
}
#[test]
fn masked_k5() {
    masked::<K5>(Lambda::L128);
}
#[test]
fn masked_k4() {
    masked::<K4>(Lambda::L100);
}
