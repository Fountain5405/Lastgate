//! d1-zk-test, Gate B (and Gate C with ZK_SET=c): honest-verifier zero knowledge of the interactive
//! protocol as coded, with supplied challenges. Lab tests: run with `--ignored --nocapture`.
//! T1 simulator accepted; T2 replay; T3 exact rank over F (KoalaBear), K elements as coordinates.
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng, TryCryptoRng, TryRng};
use sidecar::testgen::random_tx;
use sidecar::tx::{Public, Witness};
use smallwood::field::{Ext, F, K5, rand_f};
use smallwood::lcs::zk_control;
use smallwood::prover::prove_with_challenges_for_tests;
use smallwood::transcript::Supplied;
use smallwood::verifier::{verify_custom_params_for_tests, verify_with_challenges_for_tests};
use smallwood::zk_sim::{random_challenges, read_off, simulate, simulate_from};
use smallwood::{Lambda, Params, verify};
use std::convert::Infallible;

type K = K5;

/// Gate B: the crate's toy set (spec 8.1). Gate C (ZK_SET=c): lambda 128, N = 1024, s of `Params::best`.
fn params() -> Params {
    match std::env::var("ZK_SET").as_deref() {
        Ok("c") => Params::best(Lambda::L128, 1024),
        _ => Params::custom(Lambda::L128, 1024, 32, 2, 12, 15_080).expect("toy params"),
    }
}

fn env(name: &str, d: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(d)
}

fn print_params(p: &Params) {
    println!(
        "params: lambda={:?} N={} s={} s'={} eta_decs={} n={} n_tot={} dP={} dQ={} eta={}",
        p.lambda, p.n_leaves(), p.s, p.s_prime, p.eta_decs, p.n, p.n_tot(), p.d_p(), p.d_q(), p.lambda.eta()
    );
}

/// Byte offsets of the items of spec 5.1.
struct Lay {
    d: usize,
    ke: usize,
    q: usize,
    rows: usize,
    md: usize,
    fixed: usize,
}

fn lay(p: &Params) -> Lay {
    let d = p.lambda.digest_len();
    let ke = 4 * p.lambda.eta();
    let q = 2 * d + 66 * ke;
    let rows = q + (2 * p.s + p.s_prime) * ke;
    let md = rows + 4 * p.s_prime * p.n_tot();
    let fixed = md + 4 * p.s_prime * p.eta_decs + 4 * p.s * p.eta_decs + p.s_prime * p.lambda.tape_len();
    assert_eq!(fixed, p.fixed_len());
    Lay { d, ke, q, rows, md, fixed }
}

/// Replace the F word at `off` by a different uniform one.
fn new_word<R: Rng>(b: &mut [u8], off: usize, rng: &mut R) {
    let old = u32::from_le_bytes(b[off..off + 4].try_into().unwrap());
    loop {
        let x = rand_f(&mut StdRng::seed_from_u64(rng.next_u64())).as_canonical_u32();
        if x != old {
            b[off..off + 4].copy_from_slice(&x.to_le_bytes());
            return;
        }
    }
}

fn new_bytes<R: Rng>(b: &mut [u8], rng: &mut R) {
    let old = b.to_vec();
    while b == old.as_slice() {
        rng.fill_bytes(b);
    }
}

/// Determined values of spec 7.1 (rows 1, 2, 7 coefficient 0, 8b M_{a,1}, 9, 12): one replaced at random.
const DETERMINED: [&str; 6] = ["root", "h_R", "Q[0]", "M_{a,1}(e_j)", "Md_k(e_j)", "sibling digest"];

fn mutate<R: Rng>(p: &Params, proof: &[u8], which: usize, rng: &mut R) -> Vec<u8> {
    let (l, mut b) = (lay(p), proof.to_vec());
    let (sp, nt) = (p.s_prime, p.n_tot());
    let j = rng.next_u32() as usize % sp;
    match which {
        0 => new_bytes(&mut b[..l.d], rng),
        1 => new_bytes(&mut b[l.d..2 * l.d], rng),
        2 => (0..l.ke / 4).for_each(|c| new_word(&mut b, l.q + 4 * c, rng)),
        3 => {
            let a = rng.next_u32() as usize % p.lambda.eta();
            new_word(&mut b, l.rows + 4 * (j * nt + p.n + 2 * a), rng)
        }
        4 => new_word(&mut b, l.md + 4 * (j * p.eta_decs + rng.next_u32() as usize % p.eta_decs), rng),
        5 => {
            let k = (b.len() - l.fixed) / l.d;
            let x = l.fixed + l.d * (rng.next_u32() as usize % k);
            new_bytes(&mut b[x..x + l.d], rng)
        }
        _ => unreachable!(),
    }
    b
}

fn tx(seed: u64) -> (Public, Witness) {
    random_tx(&mut StdRng::seed_from_u64(seed))
}

#[test]
#[ignore = "lab"]
fn t1_simulator_accepted() {
    let p = params();
    print_params(&p);
    let stmts = env("ZK_N", 100);
    let mut rng = StdRng::seed_from_u64(0xd1_7101);
    let (mut sim_ok, mut honest_ok, mut fs_rej, mut pub_rej) = (0, 0, 0, 0);
    let mut det_rej = [0usize; 6];
    for st in 0..stmts {
        let (public, w) = tx(10_000 + st as u64);
        let ch = random_challenges(&p, K::ETA, &mut rng);
        let sim = simulate::<K, _>(&public, &p, &ch, &mut rng);
        let r = verify_with_challenges_for_tests(&p, &public, &sim, &ch);
        if r.is_ok() {
            sim_ok += 1;
        } else {
            println!("T1 FAIL statement {st}: simulated proof rejected: {r:?}");
        }
        // control (a)
        let honest = prove_with_challenges_for_tests(&p, &public, &w, &ch, &mut rng).expect("prove");
        if verify_with_challenges_for_tests(&p, &public, &honest, &ch).is_ok() {
            honest_ok += 1;
        } else {
            println!("T1 control (a) FAIL statement {st}");
        }
        // control (b): the ordinary verifier (Fiat-Shamir challenges); the public entry point too
        if verify_custom_params_for_tests(&p, &public, &sim).is_err() {
            fs_rej += 1;
        } else {
            println!("T1 control (b) FAIL statement {st}: ordinary verifier accepted a simulated proof");
        }
        if verify(&p, &public, &sim).is_err() {
            pub_rej += 1;
        }
        // control (c)
        for (k, n) in det_rej.iter_mut().enumerate() {
            let bad = mutate(&p, &sim, k, &mut rng);
            if verify_with_challenges_for_tests(&p, &public, &bad, &ch).is_err() {
                *n += 1;
            } else {
                println!("T1 control (c) FAIL statement {st}: {} replaced, still accepted", DETERMINED[k]);
            }
        }
    }
    println!("T1: supplied-challenge verifier accepted {sim_ok}/{stmts} simulated proofs");
    println!("T1 control (a): accepted {honest_ok}/{stmts} honest supplied-challenge proofs");
    println!("T1 control (b): ordinary (Fiat-Shamir) verifier rejected {fs_rej}/{stmts} simulated proofs; public entry point rejected {pub_rej}/{stmts}");
    for (k, n) in det_rej.iter().enumerate() {
        println!("T1 control (c): {} replaced by random: rejected {n}/{stmts}", DETERMINED[k]);
    }
    assert_eq!((sim_ok, honest_ok, fs_rej), (stmts, stmts, stmts));
    assert!(det_rej.iter().all(|&n| n == stmts));
}

/// Replay `proof` through the simulator; returns (equal, number of F words compared, first differing word offset).
fn replay(p: &Params, public: &Public, ch: &Supplied, proof: &[u8], rng: &mut StdRng) -> (bool, usize, Option<usize>) {
    let l = lay(p);
    let mut d = read_off::<K>(p, ch, proof);
    d.hidden_leaves = (0..p.n_leaves() - p.s_prime)
        .map(|_| {
            let mut b = vec![0u8; l.d];
            rng.fill_bytes(&mut b);
            b
        })
        .collect();
    let re = simulate_from(public, p, ch, &d);
    // items 2 to 11: h_R, trace, Q, P+(E), Md(E), R(S), tapes. Items 1 and 12 are excluded.
    let (a, b) = (&proof[l.d..l.fixed], &re[l.d..l.fixed]);
    let words = (l.fixed - 2 * l.d - p.s_prime * p.lambda.tape_len()) / 4;
    let first = a.iter().zip(b).position(|(x, y)| x != y).map(|i| i + l.d);
    (a == b && proof.len() == re.len(), words, first)
}

#[test]
#[ignore = "lab"]
fn t2_replay() {
    let p = params();
    print_params(&p);
    let l = lay(&p);
    let stmts = env("ZK_N", 100);
    let mut rng = StdRng::seed_from_u64(0xd1_7202);
    let (mut eq, mut other_eq, mut words) = (0, 0, 0);
    let names = ["P_i(e_j) (free, row 8a)", "M_{a,1}(e_j)", "Md_k(e_j)", "Q[0]", "h_R"];
    let mut altered_fail = [0usize; 5];
    for st in 0..stmts {
        let (public, w) = tx(20_000 + st as u64);
        let ch = random_challenges(&p, K::ETA, &mut rng);
        let honest = prove_with_challenges_for_tests(&p, &public, &w, &ch, &mut rng).expect("prove");
        let (ok, n, first) = replay(&p, &public, &ch, &honest, &mut rng);
        words = n;
        if ok {
            eq += 1;
        } else {
            println!("T2 FAIL statement {st}: first differing byte {first:?}");
        }
        // control: a different valid transaction (different witness and statement), same challenges
        let (public2, w2) = tx(30_000 + st as u64);
        let honest2 = prove_with_challenges_for_tests(&p, &public2, &w2, &ch, &mut rng).expect("prove");
        if replay(&p, &public2, &ch, &honest2, &mut rng).0 {
            other_eq += 1;
        } else {
            println!("T2 control FAIL statement {st}: other transaction did not replay");
        }
        // control: the honest proof altered after the fact
        let (j, nt) = (rng.next_u32() as usize % p.s_prime, p.n_tot());
        for (k, n) in altered_fail.iter_mut().enumerate() {
            let mut b = honest.clone();
            match k {
                0 => new_word(&mut b, l.rows + 4 * (j * nt + rng.next_u32() as usize % p.n), &mut rng),
                1 => b = mutate(&p, &honest, 3, &mut rng),
                2 => b = mutate(&p, &honest, 4, &mut rng),
                3 => b = mutate(&p, &honest, 2, &mut rng),
                _ => b = mutate(&p, &honest, 1, &mut rng),
            }
            if !replay(&p, &public, &ch, &b, &mut rng).0 {
                *n += 1;
            } else {
                println!("T2 control FAIL statement {st}: altered {} still replays", names[k]);
            }
        }
    }
    println!("T2: replay equal on items 2..11 ({words} F words + h_R + s' tapes each) for {eq}/{stmts} honest proofs");
    println!("T2 control: different valid transaction, same challenges: replay equal {other_eq}/{stmts}");
    for (k, n) in altered_fail.iter().enumerate() {
        println!("T2 control: honest proof with {} altered after the fact: replay differs {n}/{stmts}", names[k]);
    }
    assert_eq!((eq, other_eq), (stmts, stmts));
    assert!(altered_fail.iter().all(|&n| n == stmts));
}

// ---------------------------------------------------------------- T3

/// Replays a fixed list of prover randomness words; tapes are all zero (they are copied, not ranked).
struct Script {
    v: Vec<u32>,
    i: usize,
}

impl TryRng for Script {
    type Error = Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        let x = self.v[self.i];
        self.i += 1;
        Ok(x)
    }
    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        panic!("next_u64 is not used by the prover")
    }
    fn try_fill_bytes(&mut self, d: &mut [u8]) -> Result<(), Infallible> {
        d.fill(0);
        Ok(())
    }
}
impl TryCryptoRng for Script {}

/// Prover randomness words: t, Rnd, mask pieces, Md (spec 3.9, 3.4, 3.3, 3.2 draw order).
fn rand_groups(p: &Params) -> [(&'static str, usize); 4] {
    let eta = p.lambda.eta();
    [
        ("t (66 K)", 66 * eta),
        ("Rnd (n x s')", p.n * p.s_prime),
        ("mask pieces (eta x 2(s+s'))", eta * 2 * (p.s + p.s_prime)),
        ("Md (eta_decs x (s+s'))", p.eta_decs * (p.s + p.s_prime)),
    ]
}

/// Free values: the field values the simulator draws (`Draws::field_values` order).
fn free_groups(p: &Params) -> [(&'static str, usize); 6] {
    let eta = p.lambda.eta();
    [
        ("trace msgs (66 K, deg-5 ext)", 66 * eta),
        ("Q coeffs 1..dQ (K, deg-5 ext)", p.d_q() * eta),
        ("P_i(e_j) (F)", p.s_prime * p.n),
        ("M_{a,2}(e_j) (F)", p.s_prime * eta),
        ("R_k(e_j), j in S (F)", p.s * p.eta_decs),
        ("R_k(e_j), j in E (F)", p.s_prime * p.eta_decs),
    ]
}

fn starts<const N: usize>(g: &[(&str, usize); N]) -> Vec<usize> {
    let mut v = vec![0];
    g.iter().for_each(|(_, n)| v.push(v.last().unwrap() + n));
    v
}

fn free_values(p: &Params, public: &Public, w: &Witness, ch: &Supplied, x: &[F], mode: usize) -> Vec<F> {
    zk_control::set(mode);
    let mut r = Script { v: x.iter().map(|f| f.as_canonical_u32()).collect(), i: 0 };
    let proof = prove_with_challenges_for_tests(p, public, w, ch, &mut r).expect("prove");
    assert_eq!(r.i, r.v.len(), "prover randomness not used up exactly");
    zk_control::set(0);
    read_off::<K>(p, ch, &proof).field_values()
}

fn par_eval(p: &Params, public: &Public, w: &Witness, ch: &Supplied, xs: &[Vec<F>], mode: usize) -> Vec<Vec<F>> {
    let threads = env("ZK_THREADS", 24);
    let chunk = xs.len().div_ceil(threads).max(1);
    std::thread::scope(|sc| {
        let hs: Vec<_> = xs
            .chunks(chunk)
            .map(|c| sc.spawn(move || c.iter().map(|x| free_values(p, public, w, ch, x, mode)).collect::<Vec<_>>()))
            .collect();
        hs.into_iter().flat_map(|h| h.join().expect("worker")).collect()
    })
}

fn rank(mut m: Vec<Vec<F>>) -> usize {
    let rows = m.len();
    if rows == 0 {
        return 0;
    }
    let cols = m[0].len();
    let mut r = 0;
    for c in 0..cols {
        if r == rows {
            break;
        }
        let Some(piv) = (r..rows).find(|&i| m[i][c] != F::ZERO) else { continue };
        m.swap(r, piv);
        let inv = m[r][c].inverse();
        let pr: Vec<F> = m[r][c..].iter().map(|&x| x * inv).collect();
        let bottom = &mut m[r + 1..];
        let elim = |rows: &mut [Vec<F>]| {
            for row in rows.iter_mut() {
                let f = row[c];
                if f != F::ZERO {
                    for (k, &v) in pr.iter().enumerate() {
                        row[c + k] -= f * v;
                    }
                }
            }
        };
        if bottom.len() * pr.len() < 1 << 20 {
            elim(bottom);
        } else {
            let chunk = bottom.len().div_ceil(env("ZK_THREADS", 24));
            std::thread::scope(|sc| bottom.chunks_mut(chunk).for_each(|ch| {
                sc.spawn(|| elim(ch));
            }));
        }
        r += 1;
    }
    r
}

fn sub(d: &[Vec<F>], r0: usize, r1: usize, c0: usize, c1: usize) -> Vec<Vec<F>> {
    d[r0..r1].iter().map(|row| row[c0..c1].to_vec()).collect()
}

fn rvec(rng: &mut StdRng, n: usize) -> Vec<F> {
    (0..n).map(|_| rand_f(rng)).collect()
}

fn add(a: &[F], b: &[F]) -> Vec<F> {
    a.iter().zip(b).map(|(x, y)| *x + *y).collect()
}

fn scal(c: F, a: &[F]) -> Vec<F> {
    a.iter().map(|x| c * *x).collect()
}

/// Affinity on random vectors whose first `fix` words are held at `base[..fix]`: returns, per free
/// group, the number of coordinates where additivity or homogeneity fails.
fn affinity(p: &Params, public: &Public, w: &Witness, ch: &Supplied, base: &[F], fix: usize, mode: usize, rng: &mut StdRng) -> Vec<usize> {
    let rl = base.len();
    let pre = &base[..fix];
    let with = |v: Vec<F>| [pre.to_vec(), v].concat();
    let (a, b, c) = (rvec(rng, rl - fix), rvec(rng, rl - fix), rand_f(rng));
    let xs = vec![with(vec![F::ZERO; rl - fix]), with(a.clone()), with(b.clone()), with(add(&a, &b)), with(scal(c, &a))];
    let ys = par_eval(p, public, w, ch, &xs, mode);
    let (f0, fa, fb, fab, fca) = (&ys[0], &ys[1], &ys[2], &ys[3], &ys[4]);
    let gs = starts(&free_groups(p));
    (0..gs.len() - 1)
        .map(|g| {
            (gs[g]..gs[g + 1])
                .filter(|&i| fab[i] - fa[i] - fb[i] + f0[i] != F::ZERO || fca[i] - f0[i] - c * (fa[i] - f0[i]) != F::ZERO)
                .count()
        })
        .collect()
}

struct T3Out {
    full_rank: usize,
    m: usize,
    diag: [usize; 4],
    offdiag_nonzero: usize,
    aff_full: Vec<usize>,
    aff_cond: Vec<usize>,
}

/// One (witness, challenge set): affinity checks, matrix by unit changes at a random base point, ranks.
fn t3_one(p: &Params, public: &Public, w: &Witness, ch: &Supplied, mode: usize, rng: &mut StdRng) -> T3Out {
    let rg = rand_groups(p);
    let rs = starts(&rg);
    let fg = free_groups(p);
    let fs = starts(&fg);
    let rl = *rs.last().unwrap();
    let m = *fs.last().unwrap();
    let base = rvec(rng, rl);
    let aff_full = affinity(p, public, w, ch, &base, 0, mode, rng);
    let aff_cond = affinity(p, public, w, ch, &base, rs[1], mode, rng);
    let mut xs = vec![base.clone()];
    for i in 0..rl {
        let mut x = base.clone();
        x[i] += F::ONE;
        xs.push(x);
    }
    let ys = par_eval(p, public, w, ch, &xs, mode);
    assert_eq!(ys[0].len(), m);
    // d[row = free value][col = randomness word]
    let d: Vec<Vec<F>> = (0..m).map(|r| (0..rl).map(|c| ys[c + 1][r] - ys[0][r]).collect()).collect();
    // spec 7.3 lines: t -> trace; Rnd -> P(E); mask -> Q, M2(E); Md -> R(S), R(E)
    let blocks = [(fs[0], fs[1], 0), (fs[2], fs[3], 1), (fs[1], fs[4], 2), (fs[4], fs[6], 3)];
    let diag = blocks.map(|(r0, r1, g)| {
        let rows: Vec<Vec<F>> = if g == 2 {
            // Q and M2(E) are not contiguous: Q rows then M2 rows
            sub(&d, fs[1], fs[2], rs[2], rs[3]).into_iter().chain(sub(&d, fs[3], fs[4], rs[2], rs[3])).collect()
        } else {
            sub(&d, r0, r1, rs[g], rs[g + 1])
        };
        rank(rows)
    });
    // entries that must be zero for the block-triangular reading: trace x (Rnd, mask, Md);
    // P(E) x (mask, Md); Q, M2(E) x Md
    let zero_blocks = [
        (fs[0], fs[1], rs[1], rs[4]),
        (fs[2], fs[3], rs[2], rs[4]),
        (fs[1], fs[2], rs[3], rs[4]),
        (fs[3], fs[4], rs[3], rs[4]),
    ];
    let offdiag_nonzero = zero_blocks
        .iter()
        .map(|&(r0, r1, c0, c1)| d[r0..r1].iter().map(|row| row[c0..c1].iter().filter(|x| **x != F::ZERO).count()).sum::<usize>())
        .sum();
    T3Out { full_rank: rank(d), m, diag, offdiag_nonzero, aff_full, aff_cond }
}

fn t3_run(mode: usize, wits: usize, chs: usize, tag: &str) -> Vec<T3Out> {
    let p = params();
    print_params(&p);
    let (rg, fg) = (rand_groups(&p), free_groups(&p));
    println!("{tag}: randomness words {:?} total {}", rg, rg.iter().map(|g| g.1).sum::<usize>());
    println!("{tag}: free values {:?} total {}", fg, fg.iter().map(|g| g.1).sum::<usize>());
    let mut rng = StdRng::seed_from_u64(0xd1_7303 + mode as u64);
    let mut out = Vec::new();
    for wi in 0..wits {
        let (public, w) = tx(40_000 + wi as u64);
        for ci in 0..chs {
            let ch = random_challenges(&p, K::ETA, &mut rng);
            let o = t3_one(&p, &public, &w, &ch, mode, &mut rng);
            println!(
                "{tag} witness {wi} challenges {ci}: full rank {}/{}; diag ranks t->trace {}, Rnd->P(E) {}, mask->(Q,M2(E)) {}, Md->R {}; off-diagonal nonzero {}; affinity failures per free group: full {:?}, t fixed {:?}",
                o.full_rank, o.m, o.diag[0], o.diag[1], o.diag[2], o.diag[3], o.offdiag_nonzero, o.aff_full, o.aff_cond
            );
            out.push(o);
        }
    }
    out
}

/// Expected diagonal ranks from spec 7.3.
fn expected_diag(p: &Params) -> [usize; 4] {
    let eta = p.lambda.eta();
    [66 * eta, p.n * p.s_prime, eta * (2 * p.s + p.s_prime - 1) + eta * p.s_prime, p.eta_decs * (p.s + p.s_prime)]
}

#[test]
#[ignore = "lab"]
fn t3_rank() {
    let p = params();
    let out = t3_run(0, env("ZK_WIT", 5), env("ZK_CH", 5), "T3");
    let exp = expected_diag(&p);
    println!("T3 expected diag ranks (spec 7.3) {exp:?}");
    let pass = out.iter().filter(|o| o.full_rank == o.m && o.diag == exp && o.offdiag_nonzero == 0 && o.aff_cond.iter().all(|&x| x == 0)).count();
    println!("T3: {pass}/{} (witness, challenge) pairs with full rank, spec 7.3 diagonal ranks, zero off-diagonal blocks and affinity with t fixed", out.len());
    assert_eq!(pass, out.len());
}

#[test]
#[ignore = "lab"]
fn t3_control_cut() {
    let p = params();
    let out = t3_run(1, env("ZK_WIT", 1), env("ZK_CH", 2), "T3 control 1 (deterministic cut)");
    let exp = expected_diag(&p);
    let def = out.iter().filter(|o| o.full_rank < o.m).count();
    println!("T3 control 1: rank deficit in {def}/{} runs (expected diag {exp:?})", out.len());
    assert_eq!(def, out.len());
}

#[test]
#[ignore = "lab"]
fn t3_control_zero_row() {
    let p = params();
    let out = t3_run(2, env("ZK_WIT", 1), env("ZK_CH", 2), "T3 control 2 (Rnd[0][.] = 0)");
    let exp = expected_diag(&p);
    let def = out.iter().filter(|o| o.full_rank < o.m).count();
    println!("T3 control 2: rank deficit in {def}/{} runs (expected diag {exp:?})", out.len());
    assert_eq!(def, out.len());
}

/// Weak evidence for the part that is not affine in the prover's randomness (Q): honest Q
/// coefficients against simulated ones, each F coordinate reduced mod 16, two-sample chi-square.
#[test]
#[ignore = "lab"]
fn t3_two_sample_q() {
    let p = params();
    print_params(&p);
    let samples = env("ZK_SAMPLES", 2000);
    let (public, w) = tx(40_000);
    let mut rng = StdRng::seed_from_u64(0xd1_7304);
    let ch = random_challenges(&p, K::ETA, &mut rng);
    let qn = p.d_q() * p.lambda.eta();
    let q0 = 66 * p.lambda.eta();
    let threads = env("ZK_THREADS", 24);
    let per = samples.div_ceil(threads);
    let (p_, public_, w_, ch_) = (&p, &public, &w, &ch);
    let hist = |sim: bool| -> Vec<[u32; 16]> {
        std::thread::scope(|sc| {
            let hs: Vec<_> = (0..threads)
                .map(|t| {
                    sc.spawn(move || {
                        let mut r = StdRng::seed_from_u64(0xd1_7305 + 2 * t as u64 + sim as u64 * 1000);
                        let mut h = vec![[0u32; 16]; qn];
                        for _ in 0..per {
                            let proof = if sim {
                                simulate::<K, _>(public_, p_, ch_, &mut r)
                            } else {
                                prove_with_challenges_for_tests(p_, public_, w_, ch_, &mut r).expect("prove")
                            };
                            let v = read_off::<K>(p_, ch_, &proof).field_values();
                            for i in 0..qn {
                                h[i][(v[q0 + i].as_canonical_u32() % 16) as usize] += 1;
                            }
                        }
                        h
                    })
                })
                .collect();
            let mut tot = vec![[0u32; 16]; qn];
            for h in hs {
                for (a, b) in tot.iter_mut().zip(h.join().unwrap()) {
                    (0..16).for_each(|k| a[k] += b[k]);
                }
            }
            tot
        })
    };
    let (hh, hs) = (hist(false), hist(true));
    // equal sample sizes: X^2 = sum (h - s)^2 / (h + s), 15 degrees of freedom; 0.001 critical value 37.697
    let stats: Vec<f64> = hh
        .iter()
        .zip(&hs)
        .map(|(a, b)| (0..16).map(|k| {
            let (x, y) = (a[k] as f64, b[k] as f64);
            if x + y > 0.0 { (x - y) * (x - y) / (x + y) } else { 0.0 }
        }).sum())
        .collect();
    let over = stats.iter().filter(|&&s| s > 37.697).count();
    let mean = stats.iter().sum::<f64>() / stats.len() as f64;
    println!(
        "T3 two-sample (weak evidence): {} honest vs {} simulated proofs, {qn} Q coordinates mod 16: mean X^2 {mean:.2} (15 dof, expect 15), {over}/{qn} above the 0.001 critical value (expect about {:.2})",
        per * threads, per * threads, qn as f64 * 0.001
    );
}
