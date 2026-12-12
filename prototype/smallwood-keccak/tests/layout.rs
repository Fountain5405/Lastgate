mod common;
use common::mle;
use rand::SeedableRng;
use rand::rngs::StdRng;
use smallwood_keccak::field::*;
use smallwood_keccak::keccak::*;
use smallwood_keccak::layout::*;
use smallwood_keccak::params::{Shape, Variant};

const SHAPES: [(usize, usize); 3] = [(3, 3), (1, 12), (2, 1)];
const VARIANTS: [Variant; 2] = [Variant::ZFree, Variant::ZCommitted];

fn shapes() -> Vec<Shape> {
    VARIANTS.iter().flat_map(|&v| SHAPES.map(|(n, phi)| Shape::new(v, n, phi))).collect()
}

fn full_trace(sh: &Shape, seed: u64) -> (Public, Witness, Trace) {
    let (p, w) = random_statement(sh.n, &mut StdRng::seed_from_u64(seed));
    let tr = trace(&p, &w);
    (p, w, tr)
}

fn state_bits(y0: &[u64; 4], x: &[u64; 21]) -> Vec<bool> {
    let mut s = [0u64; 25];
    s[..4].copy_from_slice(y0);
    s[4..].copy_from_slice(x);
    to_bits(&s)
}

#[test]
fn statement_kat_c2() {
    let (p, w) = statement(&[[0; 4]], &[[0; 21]]);
    let y1 = [0xF1258F7940E1DDE7u64, 0x84D5CCF933C0478A, 0xD598261EA65AA9EE, 0xBD1547306F80494D];
    assert_eq!(p.y1[0], y1);
    assert!(check(&p, &w));
    let mut bad = p.clone();
    bad.y0.push([0; 4]);
    assert!(!check(&bad, &w));
    let mut bad = p.clone();
    bad.y1.push([0; 4]);
    assert!(!check(&bad, &w));
    let mut bad = w.clone();
    bad.x.push([0; 21]);
    assert!(!check(&p, &bad));
    for bit in [0usize, 63, 64, 255] {
        let mut bad = p.clone();
        bad.y1[0][bit / 64] ^= 1 << (bit % 64);
        assert!(!check(&bad, &w));
    }
    let mut want = vec![0u8; 32];
    for l in y1 {
        want.extend_from_slice(&l.to_le_bytes());
    }
    assert_eq!(p.bytes(), want);
    assert_eq!(p.n(), 1);
}

#[test]
fn slot_index() {
    let sh = Shape::new(Variant::ZFree, 3, 3);
    assert_eq!((sh.l_g, sh.l_k), (2, 2));
    for (x, g, k) in [(0, 0, 0), (5, 1, 0), (1599, 2, 3), (2047, 3, 3)] {
        assert_eq!(idx(&sh, x, g, k), x + (g << 11) + (k << 13));
    }
}

/// parities of v over the rows of m at slot block (g, k)
fn apply(rows: &[Vec<u16>], v: &[bool], g: usize, k: usize, sh: &Shape) -> Vec<bool> {
    rows.iter().map(|r| r.iter().fold(false, |a, &c| a ^ v[idx(sh, c as usize, g, k)])).collect()
}

#[test]
fn layer_relation_every_slot_c3() {
    let m = matrices();
    for sh in shapes() {
        let (_, _, tr) = full_trace(&sh, 7);
        for j in [0, sh.d / 2, sh.d - 1] {
            let (v, v1, c) = (layer_values(&sh, &tr, j), layer_values(&sh, &tr, j + 1), round_constant_slots(&sh, j));
            for k in 0..1usize << sh.l_k {
                for g in 0..1usize << sh.l_g {
                    let (off, left, right) =
                        (apply(&m.off.rows, &v, g, k, &sh), apply(&m.left.rows, &v, g, k, &sh), apply(&m.right.rows, &v, g, k, &sh));
                    for x in 0..2048 {
                        let b = idx(&sh, x, g, k);
                        assert_eq!(v1[b], c[b] ^ off[x] ^ (!left[x] & right[x]), "{sh:?} j {j} slot {b}");
                    }
                }
            }
        }
    }
}

#[test]
fn boundaries() {
    for sh in shapes() {
        let (p, w, tr) = full_trace(&sh, 11);
        let (v0, vd) = (layer_values(&sh, &tr, 0), layer_values(&sh, &tr, sh.d));
        let nk = 1usize << sh.l_k;
        for k in 0..nk {
            for g in 0..1usize << sh.l_g {
                for x in 0..2048 {
                    let b = idx(&sh, x, g, k);
                    if g >= sh.phi || x >= 1600 {
                        assert!(!v0[b] && !vd[b]);
                    }
                }
            }
            for g in 1..sh.phi {
                for x in 0..1600 {
                    assert_eq!(v0[idx(&sh, x, g, k)], vd[idx(&sh, x, g - 1, k)]);
                }
            }
            let (first, last) = if k < sh.n {
                let mut s = state_bits(&p.y0[k], &w.x[k]);
                let first = s.clone();
                let mut st = from_bits(&s);
                f1600(&mut st);
                s = to_bits(&st);
                (first, s)
            } else {
                let mut st = [0u64; 25];
                f1600(&mut st);
                (to_bits(&[0u64; 25]), to_bits(&st))
            };
            for x in 0..1600 {
                assert_eq!(v0[idx(&sh, x, 0, k)], first[x]);
                assert_eq!(vd[idx(&sh, x, sh.phi - 1, k)], last[x]);
            }
            if k >= sh.n {
                for g in 0..sh.phi {
                    let (mut a, mut b) = ([0u64; 25], [0u64; 25]);
                    for r in 0..g * sh.d + sh.d {
                        if r < g * sh.d {
                            round(&mut a, r);
                        }
                        round(&mut b, r);
                    }
                    for x in 0..1600 {
                        assert_eq!(v0[idx(&sh, x, g, k)], to_bits(&a)[x]);
                        assert_eq!(vd[idx(&sh, x, g, k)], to_bits(&b)[x]);
                    }
                }
            }
        }
    }
}

#[test]
fn selector() {
    for sh in shapes() {
        for slot in 0..1usize << sh.l_slots() {
            let (x, g) = (slot & 2047, slot >> 11 & ((1 << sh.l_g) - 1));
            let want = sh.variant == Variant::ZCommitted || !(g == sh.phi - 1 && (256..1600).contains(&x));
            assert_eq!(sel(&sh, slot), want);
        }
    }
}

#[test]
fn witness_layout() {
    let (z_free, z_comm) = (Shape::new(Variant::ZFree, 3, 3), Shape::new(Variant::ZCommitted, 3, 3));
    assert_eq!((z_free.b, z_comm.b), (4544, 5888));
    for sh in shapes() {
        let (p, w, tr) = full_trace(&sh, 13);
        let bits = witness_bits(&sh, &tr);
        assert_eq!(bits.len(), sh.n * sh.b);
        for k in 0..sh.n {
            let mut st = state_bits(&p.y0[k], &w.x[k]);
            let mut want: Vec<bool> = st[256..].to_vec();
            let mut s = from_bits(&st);
            for r in 0..24 {
                round(&mut s, r);
                if r % sh.d == sh.d - 1 && r < 23 {
                    want.extend(to_bits(&s));
                }
            }
            if sh.variant == Variant::ZCommitted {
                st = to_bits(&s);
                want.extend_from_slice(&st[256..]);
            }
            assert_eq!(&bits[k * sh.b..(k + 1) * sh.b], &want[..], "{sh:?} block {k}");
        }
    }
}

#[test]
fn w_star_and_packing() {
    let mut rng = common::Rng(5);
    for sh in shapes() {
        let (_, _, tr) = full_trace(&sh, 17);
        let w = witness_bits(&sh, &tr);
        let masks: [u128; 16] = std::array::from_fn(|_| rng.u128());
        let ws = w_star(&sh, &w, &masks);
        assert_eq!(ws.len(), 1 << sh.l_w);
        for x in 0..128 {
            for v in 0..16 {
                assert_eq!(ws[16 * x + v], masks[v] >> x & 1 == 1);
            }
        }
        for (p, &b) in w.iter().enumerate() {
            assert_eq!(ws[2048 + p], b);
        }
        assert!(ws[2048 + w.len()..].iter().all(|&b| !b));
        let packed = pack(&sh, &ws);
        assert_eq!(packed.len(), sh.omega_i);
        for (x, e) in packed.iter().enumerate() {
            for v in 0..16 {
                assert_eq!(e.0 >> v & 1 == 1, ws[16 * x + v]);
            }
        }
        assert_eq!(unpack(&sh, &packed), ws);
    }
}

#[test]
fn affine_maps_2_5() {
    for sh in shapes() {
        let (p, _, tr) = full_trace(&sh, 19);
        let w = witness_bits(&sh, &tr);
        let ws = w_star(&sh, &w, &[0xDEADBEEF_u128; 16]);
        let (am, bi, bo) = (affine_maps(&sh), b_in(&sh, &p), b_out(&sh, &p));
        let (mut ain, mut aout) = (bi.clone(), bo.clone());
        for &(s, pos) in &am.a_in {
            ain[s] ^= ws[pos];
        }
        for &(s, pos) in &am.a_out {
            aout[s] ^= ws[pos];
        }
        let (v0, vd) = (layer_values(&sh, &tr, 0), layer_values(&sh, &tr, sh.d));
        for b in 0..v0.len() {
            assert_eq!(v0[b], ain[b], "{sh:?} V0 slot {b}");
            assert_eq!(sel(&sh, b) & vd[b], aout[b], "{sh:?} VD slot {b}");
        }
        let f = sh.omega_f;
        let want = if sh.variant == Variant::ZFree { (f, f - 1344 * sh.n) } else { (f - 1344 * sh.n, f - 1344 * sh.n) };
        assert_eq!((am.a_in.len(), am.a_out.len()), want);
        for m in [&am.a_in, &am.a_out] {
            assert!(m.windows(2).all(|w| w[0].0 < w[1].0), "sorted, unique slots");
            assert!(m.iter().all(|&(_, pos)| (2048..2048 + f).contains(&pos)));
        }
    }
}

#[test]
fn mle_formulas_c4() {
    let mut rng = common::Rng(23);
    for sh in shapes() {
        let (p, _, _) = full_trace(&sh, 29);
        let (bi, bo) = (b_in(&sh, &p), b_out(&sh, &p));
        let cs = [0, sh.d - 1].map(|j| round_constant_slots(&sh, j));
        for _ in 0..100 {
            let rho: Vec<K> = (0..sh.l_slots()).map(|_| rng.k()).collect();
            for (c, j) in cs.iter().zip([0, sh.d - 1]) {
                assert_eq!(c_tilde(&sh, j, &rho), mle(c, &rho));
            }
            assert_eq!(b_in_tilde(&sh, &p, &rho), mle(&bi, &rho));
            assert_eq!(b_out_tilde(&sh, &p, &rho), mle(&bo, &rho));
        }
    }
}
