mod common;
mod d3b;
use common::Rng;
use d3b::tx_cases::{forced, honest};
use d3b::{eq_at, rk256, tr0, ws_of};
use smallwood_keccak::field::K256;
use smallwood_keccak::product::*;
use smallwood_keccak::sumcheck::TraceAlloc;
use smallwood_keccak::transcript::{Transcript, label};
use std::collections::HashSet;

fn cols_of(name: &str) -> ([Vec<bool>; 3], Vec<bool>, [Vec<usize>; 3]) {
    let c = if name == "honest" { honest() } else { d3b::tx_cases::cases().into_iter().find(|c| c.name == name).unwrap() };
    let ws = ws_of(&forced(c.name));
    let b = b_rows(c.public.fee);
    (columns(table(), &b, &ws), ws, b)
}

fn trace(seed: u64) -> Vec<K256> {
    let mut rng = Rng(seed);
    (0..48).map(|_| rk256(&mut rng)).collect()
}

fn prove(cols: &[Vec<bool>; 3], t: &[K256]) -> (PcMsgs, Vec<K256>, Transcript) {
    let mut tr = tr0();
    let (m, r) = pc_prove(&mut tr, cols, t, &mut TraceAlloc::default());
    (m, r, tr)
}

/// (M_P) holds at t.
fn product_holds(o: &PcOut, t: &[K256]) -> bool {
    o.mul.psi1.eval(t) * o.mul.psi2.eval(t) == o.mul.psi3.eval(t)
}

/// (PX), (PY), (PZ) hold at t.
fn hats_hold(o: &PcOut, t: &[K256], ws: &[bool], b: &[Vec<usize>; 3]) -> bool {
    (0..3).all(|p| {
        o.hats[p].eval(t) == b_tilde(&b[p], &o.r) + pair_tilde(&table().a[p], &o.r, ws)
    })
}

#[test]
fn labels_4_2() {
    use label::*;
    assert_eq!((PC, PC_CLAIMS, PC_TAU, PC_R), (0x0E, 0x0F, 0x2E, 0x2F));
    let absorb = [ROOT, HR, OUT, L1, L1_CLAIMS, L2, MG, RS_S, RSC, LIN_Q, LIN_V, LCS_Q, MG_CTR, PC, PC_CLAIMS];
    let chal = [GAMMA, OUT_PT, L1_R, L2_ALPHA, L2_R, MERGE_GAMMA, MG_R, RS_R2, RSC_R, LIN_R, LCS_GAMMA, OPEN, MG_T, PC_TAU, PC_R];
    assert!(absorb.iter().all(|l| (0x01..=0x0F).contains(l)));
    assert!(chal.iter().all(|l| (0x21..=0x2F).contains(l)));
    assert_eq!(absorb.iter().chain(&chal).collect::<HashSet<_>>().len(), 30);
}

#[test]
fn identity_c4() {
    let mut rng = Rng(5);
    for (name, bad) in [("honest", false), ("fee_understated", true)] {
        let (cols, _, _) = cols_of(name);
        let f: Vec<bool> = (0..1 << 15).map(|r| cols[0][r] ^ (cols[1][r] & cols[2][r])).collect();
        assert_eq!(f.iter().any(|&v| v), bad, "{name}");
        assert_eq!(failing_rows(&cols).len() == 1, bad, "{name}: exactly one false row");
        for _ in 0..20 {
            let tau: Vec<K256> = (0..15).map(|_| rk256(&mut rng)).collect();
            let lhs = pc_claim_TEST_ONLY(&tau, &cols);
            let rhs = (0..f.len()).filter(|&r| f[r]).fold(K256::ZERO, |a, r| a + eq_at(&tau, r));
            assert_eq!(lhs, rhs, "{name}");
            assert_eq!(lhs != K256::ZERO, bad, "{name}");
        }
    }
}

#[test]
fn completeness() {
    let (cols, ws, b) = cols_of("honest");
    let t = trace(1);
    let (msgs, r, tp) = prove(&cols, &t);
    assert_eq!(msgs.rounds.len(), 15);
    let (mut tv, mut alloc) = (tr0(), TraceAlloc::default());
    let o = pc_verify(&mut tv, &msgs, &mut alloc).unwrap();
    assert_eq!(tv.state(), tp.state());
    assert_eq!(alloc.used(), 48);
    assert_eq!(o.r, r);
    assert!(product_holds(&o, &t));
    assert!(hats_hold(&o, &t, &ws, &b));
    // wrong shape
    let mut short = msgs.clone();
    short.rounds.pop();
    assert!(pc_verify(&mut tr0(), &short, &mut TraceAlloc::default()).is_err());
}

#[test]
fn false_row() {
    let (cols, _, _) = cols_of("fee_understated");
    assert!(!failing_rows(&cols).is_empty());
    for seed in 0..20 {
        let t = trace(100 + seed);
        let (msgs, _, _) = prove(&cols, &t);
        let o = pc_verify(&mut tr0(), &msgs, &mut TraceAlloc::default()).unwrap();
        assert!(!product_holds(&o, &t), "seed {seed}");
    }
}

#[test]
fn tamper_message() {
    let (cols, ws, b) = cols_of("honest");
    let t = trace(2);
    let (msgs, _, _) = prove(&cols, &t);
    let one = K256::ONE;
    let mut variants = Vec::new();
    for i in 0..15 {
        for j in 0..3 {
            let mut m = msgs.clone();
            m.rounds[i][j] = m.rounds[i][j] + one;
            variants.push(m);
        }
    }
    for j in 0..3 {
        let mut m = msgs.clone();
        m.vals[j] = m.vals[j] + one;
        variants.push(m);
    }
    assert_eq!(variants.len(), 48);
    for (k, m) in variants.iter().enumerate() {
        let o = pc_verify(&mut tr0(), m, &mut TraceAlloc::default()).unwrap();
        assert!(!product_holds(&o, &t) || !hats_hold(&o, &t, &ws, &b), "variant {k}");
    }
}
