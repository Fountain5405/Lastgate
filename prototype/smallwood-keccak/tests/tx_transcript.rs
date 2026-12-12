//! Transcript tests of D3b spec 8.7 and the C.7 skeleton (C.10).
mod common;
mod d3b;
use common::{no_panic, seeded};
use d3b::tx_cases::forced;
use d3b::{chosen, kat_proof};
use smallwood_keccak::params::ParamSet;
use smallwood_keccak::transcript::label::*;
use smallwood_keccak::transcript::{Op, init_data_tx, record_ops, replay_ops};
use smallwood_keccak::prover::finish_TEST_ONLY;
use smallwood_keccak::tx::{TxHooks, prove_tx_until_q_TEST_ONLY};
use smallwood_keccak::tx_ref::{TxPublic, kat_tx, random_tx};
use smallwood_keccak::{inspect_tx, prove_tx, verify_tx};
use std::sync::OnceLock;

/// The second set of the 5.4 search: phi = 3 (D = 8, an unused group), with its proof.
fn second() -> &'static (ParamSet, TxPublic, Vec<u8>) {
    static S: OnceLock<(ParamSet, TxPublic, Vec<u8>)> = OnceLock::new();
    S.get_or_init(|| {
        let ps = ParamSet::best_tx(3, 4096).unwrap();
        assert_eq!((ps.shape.phi, ps.shape.d), (3, 8));
        let (public, w) = random_tx(&mut seeded(5), 15);
        let proof = prove_tx(&ps, &public, &w, &mut seeded(1)).expect("prove_tx");
        (ps, public, proof)
    })
}

/// The recorded operation list of `verify_tx` (which must accept).
fn record(ps: &ParamSet, public: &TxPublic, proof: &[u8]) -> Vec<Op> {
    let (r, ops) = record_ops(|| verify_tx(ps, public, proof));
    r.expect("verify_tx");
    ops
}

fn sets() -> [(ParamSet, TxPublic, Vec<u8>); 2] {
    let (public, _) = kat_tx();
    let (ps2, public2, proof2) = second().clone();
    let info = inspect_tx(&ps2, &public2, &proof2).expect("inspect_tx");
    assert!((0..5).all(|i| (i + 1..5).all(|j| info.gammas[i] != info.gammas[j])), "second set: gammas pairwise distinct");
    [(chosen(), public, kat_proof().to_vec()), (ps2, public2, proof2)]
}

fn heads(ops: &[Op]) -> Vec<[u8; 32]> {
    ops.iter().filter_map(|o| if let Op::Chal { head, .. } = o { Some(*head) } else { None }).collect()
}

/// The counters of the proof, from the MG_CTR absorbs.
fn ctrs(ops: &[Op]) -> Vec<u8> {
    ops.iter().filter_map(|o| match o { Op::Absorb { label: MG_CTR, data } => Some(data[0]), _ => None }).collect()
}

/// How the consumer reads a stream: exactly n bytes, or a multiple of m of at least min.
#[derive(Clone, Copy)]
enum Read { Any, Exact(usize), Mult(usize, usize) }
#[derive(Clone, Copy)]
enum E { Abs(u8, usize), Chal(u8, Option<u8>, Read) }

/// 4.2 / C.7 in order; `sized` fixes the byte lengths of the chosen set (C.7), else lengths and reads are free.
fn skeleton(ps: &ParamSet, ctrs: &[u8], sized: bool) -> Vec<E> {
    let sh = &ps.shape;
    let (d, lz, lw, ls) = (sh.d, sh.l_z as usize, sh.l_w as usize, sh.l_star as usize);
    let a = |l: u8, n: usize| E::Abs(l, if sized { n } else { usize::MAX });
    let c = |l: u8, n: usize| E::Chal(l, None, if sized { Read::Exact(n) } else { Read::Any });
    let mut v = vec![a(ROOT, 32), c(GAMMA, 52470), a(HR, 32), c(OUT_PT, 640), a(OUT, 32)];
    for _ in 0..d {
        for _ in 0..11 + lz {
            v.extend([a(L1, 96), c(L1_R, 32)]);
        }
        v.extend([a(L1_CLAIMS, 96), c(L2_ALPHA, 96)]);
        for _ in 0..11 {
            v.extend([a(L2, 64), c(L2_R, 32)]);
        }
    }
    v.push(c(PC_TAU, 480));
    for _ in 0..15 {
        v.extend([a(PC, 96), c(PC_R, 32)]);
    }
    v.extend([a(PC_CLAIMS, 96), c(MERGE_GAMMA, 160)]);
    for i in 0..lw {
        v.push(a(MG, 64));
        if i < 4 {
            v.push(c(MG_R, 32));
        } else {
            let ctr = ctrs[i - 4];
            v.extend((0..=ctr).map(|k| E::Chal(MG_T, Some(k), if sized { Read::Exact(32) } else { Read::Any })));
            v.push(a(MG_CTR, 1));
        }
    }
    v.extend([a(RS_S, 512), c(RS_R2, 256)]);
    for _ in 0..ls {
        v.extend([a(RSC, 64), c(RSC_R, 32)]);
    }
    let any = |l| E::Chal(l, None, if sized { Read::Mult(32, 32) } else { Read::Any });
    v.extend([a(LIN_Q, 224), any(LIN_R), a(LIN_V, 32), c(LCS_GAMMA, 128), a(LCS_Q, 5952)]);
    v.push(E::Chal(OPEN, None, if sized { Read::Mult(4, 112) } else { Read::Any }));
    v
}

fn check_ops(ops: &[Op], sk: &[E], what: &str) {
    assert_eq!(ops.len() - 1, sk.len(), "{what}: operation count");
    assert!(matches!(ops[0], Op::Init { .. }), "{what}: INIT first");
    for (i, (op, e)) in ops[1..].iter().zip(sk).enumerate() {
        match (op, e) {
            (Op::Absorb { label, data }, E::Abs(l, n)) => {
                assert_eq!(label, l, "{what}: op {i} label");
                assert!(*n == usize::MAX || data.len() == *n, "{what}: op {i} (absorb {l:#04x}) data length {}", data.len());
            }
            (Op::Chal { label, ctr, read, .. }, E::Chal(l, c, r)) => {
                assert_eq!((label, ctr), (l, c), "{what}: op {i} label and counter");
                match *r {
                    Read::Any => {}
                    Read::Exact(n) => assert_eq!(*read, n, "{what}: op {i} (chal {l:#04x}) read"),
                    Read::Mult(m, min) => assert!(read % m == 0 && *read >= min, "{what}: op {i} (chal {l:#04x}) read {read}"),
                }
            }
            _ => panic!("{what}: op {i} is {op:?}, expected the other kind"),
        }
    }
}

#[test]
fn label_order() {
    for (ps, public, proof) in sets() {
        let ops = record(&ps, &public, &proof);
        let ctrs = ctrs(&ops);
        assert_eq!(ctrs.len(), ps.shape.l_star as usize);
        check_ops(&ops, &skeleton(&ps, &ctrs, false), &format!("phi {}", ps.shape.phi));
    }
}

#[test]
fn skeleton_c7() {
    let ps = chosen();
    let sh = &ps.shape;
    assert_eq!((sh.d, sh.l_z, sh.l_w, sh.l_star, ps.s, ps.s_prime, ps.eta_decs, ps.n_tot()), (6, 9, 19, 15, 79, 28, 53, 495));
    let ops = record(&ps, &d3b_public(), kat_proof());
    let ctrs = ctrs(&ops);
    check_ops(&ops, &skeleton(&ps, &ctrs, true), "C.7");
    let Op::Init { data } = &ops[0] else { unreachable!() };
    assert_eq!(data.len(), 243);
    let absorbs: Vec<&Vec<u8>> = ops.iter().filter_map(|o| if let Op::Absorb { data, .. } = o { Some(data) } else { None }).collect();
    assert_eq!((absorbs.len(), absorbs.iter().map(|d| d.len()).sum::<usize>()), (264, 26_863));
    let streams = ops.iter().filter(|o| matches!(o, Op::Chal { .. })).count();
    assert_eq!(streams - ctrs.iter().map(|&c| c as usize).sum::<usize>(), 249);
    assert_eq!(items_tie_proof(&ops, kat_proof()), 26_863);
}

/// The Absorb data are items 1 to 11 of the proof: the same bytes in absorb order, the counters (item 6) after the merge messages.
/// Returns their length.
fn items_tie_proof(ops: &[Op], proof: &[u8]) -> usize {
    let (mut items, mut cs, mut at) = (Vec::new(), Vec::new(), 0);
    for o in ops {
        if let Op::Absorb { label, data } = o {
            if *label == MG_CTR {
                cs.extend_from_slice(data);
            } else {
                items.extend_from_slice(data);
                if *label == MG {
                    at = items.len();
                }
            }
        }
    }
    items.splice(at..at, cs);
    assert!(items == proof[..items.len()], "items 1 to 11");
    items.len()
}

#[test]
fn absorbs_are_proof_items() {
    for (ps, public, proof) in sets() {
        let n = items_tie_proof(&record(&ps, &public, &proof), &proof);
        assert!(n > 0 && n < proof.len(), "phi {}", ps.shape.phi);
    }
}

fn d3b_public() -> TxPublic {
    kat_tx().0
}

/// Every value of items 1 to 11: (op index, byte offset), 32-byte chunks except the two digests (32 bytes too) and the counters (1 byte).
fn values(ops: &[Op]) -> Vec<(usize, usize)> {
    let mut v = Vec::new();
    for (i, o) in ops.iter().enumerate() {
        if let Op::Absorb { label, data } = o {
            let step = if *label == MG_CTR { 1 } else { 32 };
            assert_eq!(data.len() % step, 0);
            v.extend((0..data.len() / step).map(|k| (i, k * step)));
        }
    }
    v
}

#[test]
fn flip_test() {
    for (ps, public, proof) in sets() {
        let mut ops = record(&ps, &public, &proof);
        let base = heads(&ops);
        assert_eq!(replay_ops(ps.proto, &ops), base, "replay of the unchanged list");
        let vals = values(&ops);
        if ps.shape.phi == 4 {
            assert_eq!(vals.len(), 854);
        }
        let last_l2 = ops.iter().rposition(|o| matches!(o, Op::Absorb { label: L2, .. })).unwrap();
        // before[i]: the number of challenges before op i, i.e. the index of the first head it can change.
        let before: Vec<usize> = ops.iter().scan(0, |n, o| { let b = *n; *n += matches!(o, Op::Chal { .. }) as usize; Some(b) }).collect();
        let next = |l: u8| before[last_l2 + ops[last_l2..].iter().position(|o| matches!(o, Op::Chal { label, .. } if *label == l)).unwrap()];
        let (l2_r, tau) = (next(L2_R), next(PC_TAU));
        for (i, off) in vals {
            let c = before[i];
            let (Op::Absorb { data, .. } | Op::Init { data }) = &mut ops[i] else { unreachable!() };
            data[off] ^= 1;
            let r = replay_ops(ps.proto, &ops);
            let (Op::Absorb { data, .. } | Op::Init { data }) = &mut ops[i] else { unreachable!() };
            data[off] ^= 1;
            assert_eq!(r.len(), base.len());
            assert_eq!(r[..c], base[..c], "op {i} offset {off}: an earlier challenge changed");
            assert!((c..r.len()).all(|k| r[k] != base[k]), "op {i} offset {off}: a later challenge did not change");
            if i == last_l2 {
                // The last level-2 message of layer 0: the last L2_R and PC_TAU.
                assert!(r[l2_r] != base[l2_r] && r[tau] != base[tau]);
            }
        }
    }
}

#[test]
fn public_inputs() {
    for (ps, public, proof) in sets() {
        public_inputs_at(&ps, &public, &proof);
    }
}

fn public_inputs_at(ps: &ParamSet, public: &TxPublic, proof: &[u8]) {
    let (ps, public) = (ps.clone(), public.clone());
    let ops = record(&ps, &public, proof);
    let base = heads(&ops);
    assert_eq!(ops[0], Op::Init { data: init_data_tx(&ps, &public) });
    let mut changed: Vec<TxPublic> = Vec::new();
    let mut edit = |f: &dyn Fn(&mut TxPublic)| {
        let mut p = public.clone();
        f(&mut p);
        changed.push(p);
    };
    edit(&|p| p.tree_root[0] ^= 1);
    edit(&|p| p.nf[0][0] ^= 1);
    edit(&|p| p.nf[1][0] ^= 1);
    edit(&|p| p.out_rec[0][0] ^= 1);
    edit(&|p| p.out_rec[1][0] ^= 1);
    edit(&|p| p.fee ^= 1);
    assert!(!public.msg.is_empty());
    edit(&|p| p.msg[0] ^= 1);
    edit(&|p| p.msg.push(0));
    edit(&|p| {
        p.msg.pop();
    });
    assert_eq!(changed.len(), 9);
    let differs = |data: Vec<u8>| {
        let mut o = ops.clone();
        let Op::Init { data: d } = &mut o[0] else { unreachable!() };
        assert_ne!(*d, data, "Init data");
        *d = data;
        let r = replay_ops(ps.proto, &o);
        assert_eq!(r.len(), base.len());
        assert!((0..r.len()).all(|k| r[k] != base[k]), "every challenge from GAMMA on");
    };
    for p in &changed {
        differs(init_data_tx(&ps, p));
        let r = no_panic(|| verify_tx(&ps, p, proof));
        assert!(r.is_err(), "verify_tx accepted a changed public input");
    }
    let Op::Init { data } = &ops[0] else { unreachable!() };
    for w in 0..14 {
        let mut d = data.clone();
        let x = u32::from_le_bytes(d[4 * w..4 * w + 4].try_into().unwrap()) + 1;
        d[4 * w..4 * w + 4].copy_from_slice(&x.to_le_bytes());
        differs(d);
    }
}

/// 8.7 item 4: the forced prover of fee_understated sends m_X + delta and m_Y + delta.
#[test]
fn delta_prover_rejected() {
    let case = d3b::tx_cases::cases().into_iter().find(|c| c.name == "fee_understated").unwrap();
    let hooks = TxHooks { skip_check: true, filling: Some(forced(case.name)), pc_delta: true, ..Default::default() };
    // One forced proof: its commitment half is inspected below, and `finish` turns it into the proof.
    let c = prove_tx_until_q_TEST_ONLY(&chosen(), &case.public, &case.witness, &mut seeded(1), &hooks);
    let proof = finish_TEST_ONLY(&c, &c.q()).0;
    let r = no_panic(|| verify_tx(&chosen(), &case.public, &proof));
    assert!(r.is_err(), "verify_tx accepted the delta proof");
    // Below the LCS: L1 and L2 hold on u (the delta makes (M_P) true), so E_fin or RS must fail.
    let (cs, u) = (c.constraints(), c.u());
    assert!(cs[2].lhs(u) == cs[2].rhs && cs[3].lhs(u) == cs[3].rhs, "L1 and L2 hold");
    assert!(cs[0].lhs(u) != cs[0].rhs || cs[1].lhs(u) != cs[1].rhs, "E_fin or RS fails");
}
