use p3_field::PrimeCharacteristicRing;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng, TryCryptoRng, TryRng};
use smallwood::Lambda;
use smallwood::decs::*;
use smallwood::field::*;
use smallwood::poly::*;
use smallwood::transcript::Stream;
use smallwood::Params;

fn kat(name: &str) -> &'static str {
    include_str!("kat.txt")
        .lines()
        .find_map(|l| l.strip_prefix(name)?.strip_prefix(' '))
        .unwrap_or_else(|| panic!("no kat {name}"))
}

fn hexs(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn rand_f(rng: &mut StdRng) -> F {
    let mut bytes = vec![0u8; 64];
    rng.fill_bytes(&mut bytes);
    Stream::from_bytes(bytes).f()
}

fn rand_fs(rng: &mut StdRng, n: usize) -> Vec<F> {
    (0..n).map(|_| rand_f(rng)).collect()
}

fn rand_set(rng: &mut StdRng, n: usize, k: usize) -> Vec<usize> {
    let mut s = std::collections::BTreeSet::new();
    while s.len() < k {
        s.insert(rng.next_u32() as usize % n);
    }
    s.into_iter().collect()
}

fn small() -> Params {
    Params::custom(Lambda::L128, 256, 8, 4, 6, 64).unwrap()
}

fn real() -> Params {
    Params::best(Lambda::L128, 4096)
}

struct Fixture {
    p: Params,
    prover: DecsProver,
    gamma: Vec<F>,
    hr: Vec<u8>,
}

fn rows(p: &Params, rng: &mut StdRng) -> Vec<Vec<F>> {
    (0..p.n_tot()).map(|_| rand_fs(rng, p.d_p() + 1)).collect()
}

fn fixture_with(p: Params, rows: Vec<Vec<F>>, rng: &mut StdRng) -> Fixture {
    let mut prover = DecsProver::commit(&p, &rows, rng);
    let gamma = rand_fs(rng, p.eta_decs * p.n_tot());
    let hr = prover.h_r(&gamma);
    Fixture { p, prover, gamma, hr }
}

fn fixture(p: Params, seed: u64) -> Fixture {
    let mut rng = StdRng::seed_from_u64(seed);
    let r = rows(&p, &mut rng);
    fixture_with(p, r, &mut rng)
}

fn rv(f: &Fixture, e: &[usize]) -> Vec<Vec<F>> {
    e.iter().map(|&j| f.prover.row_values(j)).collect()
}

fn check(f: &Fixture, e: &[usize], rv: &[Vec<F>], op: &DecsOpening) -> bool {
    decs_verify(&f.p, f.prover.root(), &f.gamma, &f.hr, e, rv, op)
}

#[test]
fn honest_small_and_real() {
    for (p, seed) in [(small(), 1), (real(), 2)] {
        let f = fixture(p, seed);
        let mut rng = StdRng::seed_from_u64(99);
        for _ in 0..3 {
            let e = rand_set(&mut rng, f.p.n_leaves(), f.p.s_prime);
            let op = f.prover.open(&e);
            assert_eq!(op.md_at_e.len(), f.p.s_prime);
            assert_eq!(op.r_at_s.len(), f.p.s);
            assert!(check(&f, &e, &rv(&f, &e), &op));
        }
    }
}

#[test]
fn unopened_set_is_smallest_not_in_e() {
    let p = small();
    assert_eq!(unopened_set(&p, &[0, 2, 3, 9]), vec![1, 4, 5, 6, 7, 8, 10, 11]);
    assert_eq!(unopened_set(&p, &[100, 101, 102, 103]), (0..8).collect::<Vec<_>>());
}

#[test]
fn bad_degree_row_always_rejected() {
    let p = small();
    let mut rng = StdRng::seed_from_u64(3);
    let mut r = rows(&p, &mut rng);
    r[2].push(F::from_u32(rng.next_u32() % 1000 + 1)); // degree d_p + 1
    let f = fixture_with(p, r, &mut rng);
    for _ in 0..50 {
        let e = rand_set(&mut rng, f.p.n_leaves(), f.p.s_prime);
        let op = f.prover.open(&e);
        assert!(!check(&f, &e, &rv(&f, &e), &op));
    }
}

#[test]
fn single_tampering_rejected() {
    let f = fixture(small(), 4);
    let mut rng = StdRng::seed_from_u64(5);
    let e = rand_set(&mut rng, 256, f.p.s_prime);
    let op = f.prover.open(&e);
    let rows_ = rv(&f, &e);
    assert!(check(&f, &e, &rows_, &op));
    let one = F::ONE;

    let mut r2 = rows_.clone();
    r2[1][3] += one;
    assert!(!check(&f, &e, &r2, &op));
    let mut o = op.clone();
    o.md_at_e[2][1] += one;
    assert!(!check(&f, &e, &rows_, &o));
    let mut o = op.clone();
    o.r_at_s[3][0] += one;
    assert!(!check(&f, &e, &rows_, &o));
    let mut o = op.clone();
    o.tapes[0][5] ^= 1;
    assert!(!check(&f, &e, &rows_, &o));
    assert!(!op.siblings.is_empty());
    for i in 0..op.siblings.len() {
        let mut o = op.clone();
        o.siblings[i][0] ^= 1;
        assert!(!check(&f, &e, &rows_, &o));
    }
    let mut hr = f.hr.clone();
    hr[0] ^= 1;
    assert!(!decs_verify(&f.p, f.prover.root(), &f.gamma, &hr, &e, &rows_, &op));
    let mut root = f.prover.root().to_vec();
    root[0] ^= 1;
    assert!(!decs_verify(&f.p, &root, &f.gamma, &f.hr, &e, &rows_, &op));
    for i in [0, 7, f.gamma.len() - 1] {
        let mut g = f.gamma.clone();
        g[i] += one;
        assert!(!decs_verify(&f.p, f.prover.root(), &g, &f.hr, &e, &rows_, &op));
    }
}

#[test]
fn bad_e_rejected_without_panic() {
    let f = fixture(small(), 6);
    let e = vec![3usize, 10, 77, 200];
    let op = f.prover.open(&e);
    let rows_ = rv(&f, &e);
    assert!(check(&f, &e, &rows_, &op));
    for bad in [
        vec![3, 10, 77, 77],
        vec![3, 10, 77, 256],
        vec![3, 10, 77, usize::MAX],
        vec![10, 3, 77, 200],
        vec![3, 10, 77],
        vec![3, 10, 77, 200, 201],
        vec![],
    ] {
        assert!(!check(&f, &bad, &rows_, &op));
        let rb: Vec<Vec<F>> = bad.iter().map(|_| rows_[0].clone()).collect();
        assert!(!check(&f, &bad, &rb, &op));
    }
}

#[test]
fn wrong_lengths_rejected_without_panic() {
    let f = fixture(small(), 7);
    let e = vec![3usize, 10, 77, 200];
    let op = f.prover.open(&e);
    let rows_ = rv(&f, &e);
    let mut cases: Vec<DecsOpening> = Vec::new();
    let mut add = |f: &dyn Fn(&mut DecsOpening)| {
        let mut o = op.clone();
        f(&mut o);
        cases.push(o);
    };
    add(&|o| { o.md_at_e.pop(); });
    add(&|o| { o.md_at_e.push(vec![F::ONE; 6]); });
    add(&|o| { o.md_at_e[0].pop(); });
    add(&|o| { o.md_at_e[1].push(F::ONE); });
    add(&|o| { o.r_at_s.pop(); });
    add(&|o| { o.r_at_s.push(vec![F::ONE; 6]); });
    add(&|o| { o.r_at_s[0].pop(); });
    add(&|o| { o.r_at_s[7].push(F::ONE); });
    add(&|o| { o.tapes.pop(); });
    add(&|o| { o.tapes.push(vec![0; 16]); });
    add(&|o| { o.tapes[0].pop(); });
    add(&|o| { o.tapes[2].push(0); });
    add(&|o| { o.siblings.pop(); });
    add(&|o| { o.siblings.push(vec![0; 32]); });
    add(&|o| { o.siblings[0].pop(); });
    add(&|o| { o.siblings[0].push(0); });
    add(&|o| { o.md_at_e.clear(); o.r_at_s.clear(); o.tapes.clear(); o.siblings.clear(); });
    for o in &cases {
        assert!(!check(&f, &e, &rows_, o));
    }
    let mut r = rows_.clone();
    r.pop();
    assert!(!check(&f, &e, &r, &op));
    let mut r = rows_.clone();
    r[0].pop();
    assert!(!check(&f, &e, &r, &op));
    let mut r = rows_.clone();
    r[3].push(F::ONE);
    assert!(!check(&f, &e, &r, &op));
    assert!(!check(&f, &e, &[], &op));
    let root = f.prover.root();
    for g in [&f.gamma[1..], &[][..], &[&f.gamma[..], &[F::ONE]].concat()[..]] {
        assert!(!decs_verify(&f.p, root, g, &f.hr, &e, &rows_, &op));
    }
    for hr in [&f.hr[1..], &[][..], &[&f.hr[..], &[0u8]].concat()[..]] {
        assert!(!decs_verify(&f.p, root, &f.gamma, hr, &e, &rows_, &op));
    }
    for rt in [&root[1..], &[][..], &[root, &[0u8]].concat()[..]] {
        assert!(!decs_verify(&f.p, rt, &f.gamma, &f.hr, &e, &rows_, &op));
    }
}

#[test]
fn eval_on_dom_matches_eval() {
    let mut rng = StdRng::seed_from_u64(8);
    for log_n in [10u32, 12] {
        let c = rand_fs(&mut rng, 87);
        let v = eval_on_dom(&c, log_n);
        assert_eq!(v.len(), 1 << log_n);
        for (j, y) in v.iter().enumerate() {
            assert_eq!(*y, eval(&c, dom_point(log_n, j)));
        }
    }
}

#[test]
fn interpolate_roundtrip() {
    let mut rng = StdRng::seed_from_u64(9);
    for _ in 0..100 {
        let mut xs: Vec<F> = Vec::new();
        while xs.len() < 87 {
            let x = rand_f(&mut rng);
            if !xs.contains(&x) {
                xs.push(x);
            }
        }
        let ys = rand_fs(&mut rng, 87);
        let c = interpolate(&xs, &ys);
        assert_eq!(c.len(), 87);
        for (x, y) in xs.iter().zip(&ys) {
            assert_eq!(eval(&c, *x), *y);
        }
    }
}

#[test]
fn interpolate_over_k() {
    let mut rng = StdRng::seed_from_u64(10);
    let xs: Vec<F> = (1..=6).map(F::from_u32).collect();
    let ys: Vec<K5> = (0..6).map(|_| K5::from_coords(&rand_fs(&mut rng, 5))).collect();
    let c = interpolate(&xs, &ys);
    for (x, y) in xs.iter().zip(&ys) {
        assert_eq!(eval(&c, *x), *y);
    }
}

#[test]
fn kat_values() {
    for (l, n) in [(Lambda::L128, 128), (Lambda::L100, 100)] {
        let tape: Vec<u8> = (0..l.tape_len() as u8).collect();
        let fs = |v: &[u32]| -> Vec<F> { v.iter().map(|&x| F::from_u32(x)).collect() };
        let u = leaf_digest(l, 5, &fs(&[1, 2, 3]), &fs(&[4, 5]), &tape);
        assert_eq!(hexs(&u), kat(&format!("decs{n}.leaf.j5")));
        let hr = r_poly_hash(l, &[fs(&[1, 2, 3, 4]), fs(&[5, 6, 7, 8])]);
        assert_eq!(hexs(&hr), kat(&format!("decs{n}.hr.2x4")));
    }
}

#[test]
fn hand_built_params_do_not_panic() {
    let f = fixture(small(), 21);
    let e: Vec<usize> = (0..f.p.s_prime).collect();
    let (rvs, op) = (rv(&f, &e), f.prover.open(&e));
    assert!(check(&f, &e, &rvs, &op));
    let muts: [fn(&mut Params); 7] = [
        |p| p.log_n = 30,
        |p| p.log_n = 64,
        |p| p.s = 0,
        |p| p.s_prime = 0,
        |p| p.n = 0,
        |p| p.s_prime = usize::MAX,
        |p| p.eta_decs = 0,
    ];
    for m in muts {
        let mut p = f.p.clone();
        m(&mut p);
        let r = std::panic::catch_unwind(|| decs_verify(&p, f.prover.root(), &f.gamma, &f.hr, &e, &rvs, &op));
        assert!(matches!(r, Ok(false)));
    }
}

/// The word stream of tools/kat.py `itemdecs`: w_k = (k * 0x9E3779B1 + 12345) mod 2^32; not random, a test fixture.
struct Words(u64);

impl Words {
    fn word(&mut self) -> u32 {
        let w = (self.0.wrapping_mul(0x9E37_79B1).wrapping_add(12345) & 0xffff_ffff) as u32;
        self.0 += 1;
        w
    }
}

impl TryRng for Words {
    type Error = std::convert::Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        Ok(self.word())
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        let lo = u64::from(self.word());
        Ok(lo | u64::from(self.word()) << 32)
    }
    /// One word per 4-byte chunk (a partial last chunk takes the low bytes of one word).
    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Self::Error> {
        for c in dst.chunks_mut(4) {
            let b = self.word().to_le_bytes();
            c.copy_from_slice(&b[..c.len()]);
        }
        Ok(())
    }
}

/// Marker only: this fixture is not cryptographic, it exists to pin the draw order.
impl TryCryptoRng for Words {}

fn ints(v: &[Vec<F>]) -> String {
    use p3_field::PrimeField32;
    v.iter().flatten().map(|x| x.as_canonical_u32().to_string()).collect::<Vec<_>>().join(",")
}

/// Full DECS commit and opening against tools/kat.py (spec 3.2): pins the layout of Gamma
/// (row k, then column i), the leaf layout, the order of S and the point order e_j = g^j.
#[test]
fn kat_full_decs() {
    for (l, n) in [(Lambda::L128, 128), (Lambda::L100, 100)] {
        let p = Params::custom(l, 16, 3, 3, 2, 3).unwrap();
        let nt = p.n_tot();
        let rows: Vec<Vec<F>> = (0..nt)
            .map(|i| (0..p.d_p() + 1).map(|j| F::from_u64(((i + 1) * (j + 2) * 12345 + i * j) as u64)).collect())
            .collect();
        let mut prover = DecsProver::commit(&p, &rows, &mut Words(0));
        let gamma: Vec<F> = (0..p.eta_decs * nt).map(|x| F::from_u64((1000 * (x / nt) + 17 * (x % nt) + 5) as u64)).collect();
        let hr = prover.h_r(&gamma);
        let e = [0usize, 2, 5];
        let op = prover.open(&e);
        assert_eq!(hexs(prover.root()), kat(&format!("decsfull{n}.root")));
        assert_eq!(hexs(&hr), kat(&format!("decsfull{n}.hr")));
        assert_eq!(ints(&op.md_at_e), kat(&format!("decsfull{n}.md_at_e")));
        assert_eq!(unopened_set(&p, &e), vec![1, 3, 4]);
        assert_eq!(ints(&op.r_at_s), kat(&format!("decsfull{n}.r_at_s")));
        let hexl = |v: &[Vec<u8>]| v.iter().map(|b| hexs(b)).collect::<Vec<_>>().join(",");
        assert_eq!(hexl(&op.tapes), kat(&format!("decsfull{n}.tapes")));
        assert_eq!(hexl(&op.siblings), kat(&format!("decsfull{n}.sibs")));
        // the verifier accepts this opening
        let rv: Vec<Vec<F>> = e.iter().map(|&j| prover.row_values(j)).collect();
        assert!(decs_verify(&p, prover.root(), &gamma, &hr, &e, &rv, &op));
    }
}
