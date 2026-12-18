//! Timing: field mul chain, projective add/double, VariableBaseMSM. `bench [--smoke]`.
use ark_ec::{
    short_weierstrass::{Affine, Projective, SWCurveConfig},
    PrimeGroup, VariableBaseMSM,
};
use ark_ff::{AdditiveGroup, UniformRand};
use ark_std::rand::{rngs::StdRng, SeedableRng};
use curve383_msm::*;
use std::{hint::black_box, time::Instant};

struct Cfg {
    runs: usize,
    warm: usize,
    chain: usize,
    ns: Vec<u32>,
}

fn pct(v: &[f64], p: f64) -> f64 {
    let r = p * (v.len() - 1) as f64;
    let (lo, hi) = (r.floor() as usize, r.ceil() as usize);
    v[lo] + (v[hi] - v[lo]) * (r - lo as f64)
}

fn emit(curve: &str, op: &str, n: Option<usize>, mut v: Vec<f64>) {
    let samples: Vec<String> = v.iter().map(|x| format!("{x:.3}")).collect();
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let nn = n.map(|n| format!(" n={n}")).unwrap_or_default();
    println!(
        "BENCH curve={curve} op={op}{nn} median_ns={:.3} q1_ns={:.3} q3_ns={:.3} runs={} samples_ns={}",
        pct(&v, 0.5), pct(&v, 0.25), pct(&v, 0.75), v.len(), samples.join(",")
    );
}

// warm-up runs, then c.runs timed runs; f returns total ns for one run, divided by `div`
fn time(c: &Cfg, div: f64, mut f: impl FnMut() -> u128) -> Vec<f64> {
    for _ in 0..c.warm {
        f();
    }
    (0..c.runs).map(|_| f() as f64 / div).collect()
}

fn run<C: SWCurveConfig>(name: &str, c: &Cfg) {
    let mut rng = StdRng::seed_from_u64(0x383);
    // field mul: dependent chain x = x*y
    let y = black_box(C::BaseField::rand(&mut rng));
    let x0 = C::BaseField::rand(&mut rng);
    emit(name, "fieldmul", None, time(c, (c.chain * 16) as f64, || {
        let mut x = black_box(x0);
        let t = Instant::now();
        for _ in 0..c.chain * 16 {
            x *= &y;
        }
        let e = t.elapsed().as_nanos();
        black_box(x);
        e
    }));
    // projective (Jacobian) add and double, dependent chains; operand has Z != 1
    let g: Projective<C> = Projective::<C>::generator() * C::ScalarField::rand(&mut rng);
    let q: Projective<C> = g.double() + g; // Z != 1
    emit(name, "padd", None, time(c, c.chain as f64, || {
        let mut a = black_box(g);
        let t = Instant::now();
        for _ in 0..c.chain {
            a += &q;
        }
        let e = t.elapsed().as_nanos();
        let _ = black_box(a);
        e
    }));
    emit(name, "pdbl", None, time(c, c.chain as f64, || {
        let mut a = black_box(g);
        let t = Instant::now();
        for _ in 0..c.chain {
            a.double_in_place();
        }
        let e = t.elapsed().as_nanos();
        let _ = black_box(a);
        e
    }));
    // MSM: random bases (random x with a valid y; cofactor 1) and random full-size scalars, prefixes of one set
    let max = 1usize << *c.ns.last().unwrap();
    let mut bases: Vec<Affine<C>> = Vec::with_capacity(max);
    while bases.len() < max {
        if let Some(p) = Affine::<C>::get_point_from_x_unchecked(C::BaseField::rand(&mut rng), rand_bool(&mut rng)) {
            bases.push(p);
        }
    }
    let scalars: Vec<C::ScalarField> = (0..max).map(|_| C::ScalarField::rand(&mut rng)).collect();
    for &k in &c.ns {
        let n = 1usize << k;
        emit(name, "msm", Some(n), time(c, 1.0, || {
            let t = Instant::now();
            let r = Projective::<C>::msm(&bases[..n], &scalars[..n]).unwrap();
            let e = t.elapsed().as_nanos();
            let _ = black_box(r);
            e
        }));
    }
}

fn rand_bool(rng: &mut StdRng) -> bool {
    bool::rand(rng)
}

fn main() {
    let smoke = std::env::args().any(|a| a == "--smoke");
    let c = if smoke {
        Cfg { runs: 5, warm: 1, chain: 1 << 13, ns: (9..=12).collect() }
    } else {
        Cfg { runs: 15, warm: 3, chain: 1 << 16, ns: (9..=15).collect() }
    };
    println!("BENCHCFG smoke={smoke} runs={} warmup={} chain={} fieldmul_chain={}", c.runs, c.warm, c.chain, c.chain * 16);
    run::<Helios255>("helios255", &c);
    run::<Helios383>("helios383", &c);
    run::<Selene255>("selene255", &c);
    run::<Selene383>("selene383", &c);
}
