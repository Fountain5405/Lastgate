//! Throwaway measurement: prove/verify cost of a squaring-chain circuit in FCMP++'s own
//! Generalized Bulletproofs code over Selene.
use std::time::Instant;

use ciphersuite::{group::ff::Field as _, Ciphersuite};
use generalized_bulletproofs::{
    arithmetic_circuit_proof::{ArithmeticCircuitStatement, ArithmeticCircuitWitness, LinComb, Variable},
    tests::insecure_test_generators,
    transcript::{Transcript, VerifierTranscript},
    Generators,
};
use helioselene::Selene;
use rand_core::OsRng;
use serde_json::{json, Map, Value};

type F = <Selene as Ciphersuite>::F;
type Gens = Generators<Selene>;

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

/// Constraints of the squaring chain: aR[i]-aL[i]=0, aL[i+1]-aO[i]=0, aL[0]-c=0 (2n total).
fn constraints(n: usize, c: F) -> Vec<LinComb<F>> {
    let mut v = Vec::with_capacity(2 * n);
    for i in 0..n {
        v.push(LinComb::empty().term(F::ONE, Variable::aR(i)).term(-F::ONE, Variable::aL(i)));
        if i == 0 {
            v.push(LinComb::empty().term(F::ONE, Variable::aL(0)).constant(-c));
        } else {
            v.push(LinComb::empty().term(F::ONE, Variable::aL(i)).term(-F::ONE, Variable::aO(i - 1)));
        }
    }
    v
}

fn statement<'a>(g: &'a Gens, n: usize, c: F, t: &mut Transcript) -> ArithmeticCircuitStatement<'a, Selene> {
    let commitments = t.write_commitments(vec![], vec![]);
    ArithmeticCircuitStatement::new(g.reduce(n).unwrap(), constraints(n, c), commitments).unwrap()
}

fn prove(g: &Gens, n: usize, c: F) -> Vec<u8> {
    let mut t = Transcript::new([0; 32]);
    let st = statement(g, n, c, &mut t);
    let mut aL = Vec::with_capacity(n);
    let mut x = c;
    for _ in 0..n {
        aL.push(x);
        x *= x;
    }
    let w = ArithmeticCircuitWitness::<Selene>::new(aL.clone(), aL, vec![], vec![]).unwrap();
    st.prove(&mut OsRng, &mut t, w).unwrap();
    t.complete()
}

/// Queue the one proof in a batch verifier and run the final check.
fn verify(g: &Gens, n: usize, c: F, proof: &[u8]) -> bool {
    let mut dummy = Transcript::new([0; 32]);
    let st = statement(g, n, c, &mut dummy);
    let mut t = VerifierTranscript::new([0; 32], proof);
    if t.read_commitments::<Selene>(0, 0).is_err() {
        return false;
    }
    let mut bv = Gens::batch_verifier();
    st.verify(&mut OsRng, &mut bv, &mut t).is_ok() && g.verify(bv)
}

fn write_doc(out: &str, res: &Map<String, Value>) -> std::io::Result<()> {
    let doc = json!({
        "curve": "selene",
        "crate_versions": {"monero-oxide": COMMIT, "generalized-bulletproofs": "0.1.0", "helioselene": "0.1.0", "ciphersuite": "0.4.2"},
        "threads": std::thread::available_parallelism().map_or(1, |n| n.get()),
        "results": res,
    });
    let tmp = format!("{out}.tmp");
    std::fs::write(&tmp, serde_json::to_string_pretty(&doc).unwrap())?;
    std::fs::rename(&tmp, out)
}

const COMMIT: &str = "676a83a1cdcc574241025cca099c560e2899b498";

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arg = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned();
    let out = arg("--out").unwrap_or_else(|| "results.json".into());
    let sizes: Vec<u32> = arg("--sizes")
        .unwrap_or_else(|| "8,9,12,15,16,17,18,19,20".into())
        .split(',')
        .map(|s| s.parse().expect("bad --sizes"))
        .collect();
    let reps: usize = arg("--reps").map_or(3, |s| s.parse().unwrap());
    let reps_large: usize = arg("--reps-large").map_or(1, |s| s.parse().unwrap());
    let c = F::from(3u64);

    // Negative check at the smallest size: verifier uses a different public constant.
    let k0 = *sizes.iter().min().expect("no sizes");
    let n0 = 1usize << k0;
    let g0: Gens = insecure_test_generators(&mut OsRng, n0).unwrap();
    let proof0 = prove(&g0, n0, c);
    assert!(verify(&g0, n0, c, &proof0), "positive check failed at k={k0}");
    println!("positive check k={k0}: verify OK");
    if verify(&g0, n0, F::from(4u64), &proof0) {
        eprintln!("ERROR: negative check passed (verification accepted a wrong public constant)");
        std::process::exit(1);
    }
    println!("negative check k={k0}: wrong constant rejected OK");

    let mut res = Map::new();
    for &k in &sizes {
        let n = 1usize << k;
        let r = if k <= 16 { reps } else { reps_large };
        let t = Instant::now();
        let g: Gens = insecure_test_generators(&mut OsRng, n).unwrap();
        let setup_ms = ms(t);
        let (mut prove_ms, mut verify_ms, mut bytes) = (vec![], vec![], 0);
        for _ in 0..r {
            let t = Instant::now();
            let proof = prove(&g, n, c);
            prove_ms.push(ms(t));
            let t = Instant::now();
            let ok = verify(&g, n, c, &proof);
            verify_ms.push(ms(t));
            assert!(ok, "verification failed at k={k}");
            bytes = proof.len();
        }
        println!("k{k}: gates {n} setup {setup_ms:.1} ms prove {prove_ms:?} verify {verify_ms:?} proof {bytes} B (prove OK, verify OK)");
        res.insert(
            format!("k{k}"),
            json!({"gates": n, "linear_constraints": 2 * n, "setup_ms": setup_ms,
                   "prove_ms": prove_ms, "verify_ms": verify_ms, "proof_bytes": bytes}),
        );
        write_doc(&out, &res).unwrap();
    }
}
