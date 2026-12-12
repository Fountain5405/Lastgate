//! Throwaway cost spike: curve arithmetic inside a Plonky2 circuit.
//! secp256k1 is a STAND-IN (256-bit short Weierstrass). Nothing here is Ed25519 or the 383-bit curve.
//! H = [2]G and T = [3]G: their relation to G does not matter for a cost measurement.
extern crate alloc;
mod ported;

use std::time::Instant;

use anyhow::Result;
use num::BigUint;
use plonky2::field::secp256k1_scalar::Secp256K1Scalar as Sc;
use plonky2::field::types::{Field, PrimeField, PrimeField64, Sample};
use plonky2::iop::witness::PartialWitness;
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::plonk::config::{GenericConfig, PoseidonGoldilocksConfig};
use crate::ported::ecdsa::curve::curve_types::{AffinePoint, Curve, CurveScalar};
use crate::ported::ecdsa::curve::secp256k1::Secp256K1 as Cv;
use crate::ported::ecdsa::gadgets::biguint::{BigUintTarget, WitnessBigUint};
use crate::ported::ecdsa::gadgets::curve::{AffinePointTarget, CircuitBuilderCurve};
use crate::ported::ecdsa::gadgets::curve_fixed_base::fixed_base_curve_mul_circuit;
use crate::ported::ecdsa::gadgets::curve_windowed_mul::CircuitBuilderWindowedMul;
use crate::ported::ecdsa::gadgets::nonnative::{CircuitBuilderNonNative, NonNativeTarget};
use crate::ported::u32lib::gadgets::arithmetic_u32::{CircuitBuilderU32, U32Target};
use crate::ported::u32lib::witness::WitnessU32;
use hashfam::{add_virtual_bytes, pack_u32_le, set_bytes, sha256, blake2s, ByteT};
use serde_json::json;
use sha2::Digest;

const D: usize = 2;
type Cfg = PoseidonGoldilocksConfig;
type F = <Cfg as GenericConfig<D>>::F;
type B = CircuitBuilder<F, D>;
type Pw = PartialWitness<F>;
type Pt = AffinePoint<Cv>;
type PtT = AffinePointTarget<Cv>;
type ScT = NonNativeTarget<Sc>;
// Must match the plonky2 version resolved in Cargo.lock.
const PLONKY2_VERSION: &str = "1.1.0";

// ---- native helpers ----
fn g() -> Pt {
    Cv::GENERATOR_AFFINE
}
fn mul(k: Sc, p: Pt) -> Pt {
    (CurveScalar(k) * p.to_projective()).to_affine()
}
fn add(p: Pt, q: Pt) -> Pt {
    (p + q).to_affine()
}
fn h() -> Pt {
    mul(Sc::from_canonical_u64(2), g())
}
fn t() -> Pt {
    mul(Sc::from_canonical_u64(3), g())
}
fn rand_point() -> Pt {
    mul(Sc::rand(), g())
}

// ---- circuit helpers ----
fn big<FF: Field>(b: &mut B, x: &NonNativeTarget<FF>) -> BigUintTarget {
    b.nonnative_to_canonical_biguint(x)
}
/// Private full-width (8 limb) scalar.
fn priv_scalar(b: &mut B, pw: &mut Pw, v: Sc) -> ScT {
    let s = b.add_virtual_nonnative_target::<Sc>();
    let bt = big(b, &s);
    pw.set_biguint_target(&bt, &v.to_canonical_biguint());
    s
}
/// Private 64-bit amount as a 2-limb scalar. Limbs are forced to 32 bits by the 4-bit split inside the
/// fixed-base gadget (and explicitly in the balance check). The gadget does 16 windows for 2 limbs.
fn priv_amount(b: &mut B, pw: &mut Pw, a: u64) -> ScT {
    let s = b.add_virtual_nonnative_target_sized::<Sc>(2);
    let bt = big(b, &s);
    pw.set_biguint_target(&bt, &BigUint::from(a));
    s
}
/// Private point, constrained on the curve.
fn priv_point(b: &mut B, pw: &mut Pw, p: Pt) -> PtT {
    let t = b.add_virtual_affine_point_target::<Cv>();
    for (c, v) in [(&t.x, p.x), (&t.y, p.y)] {
        let bt = big(b, c);
        pw.set_biguint_target(&bt, &v.to_canonical_biguint());
    }
    b.curve_assert_valid(&t);
    t
}
fn expose(b: &mut B, bt: &BigUintTarget, v: &BigUint, e: &mut Vec<u64>) {
    let mut d = v.to_u32_digits();
    d.resize(bt.num_limbs(), 0);
    for (l, x) in bt.limbs.iter().zip(d) {
        b.register_public_input(l.0);
        e.push(x as u64);
    }
}
/// Register a point as public inputs; push the expected (native) limbs.
fn public_point(b: &mut B, p: &PtT, v: Pt, e: &mut Vec<u64>) {
    let (bx, by) = (big(b, &p.x), big(b, &p.y));
    expose(b, &bx, &v.x.to_canonical_biguint(), e);
    expose(b, &by, &v.y.to_canonical_biguint(), e);
}
fn public_scalar(b: &mut B, s: &ScT, v: Sc, e: &mut Vec<u64>) {
    let bt = big(b, s);
    expose(b, &bt, &v.to_canonical_biguint(), e);
}
/// a*b + c in the scalar field.
fn scalar_arith(b: &mut B, x: &ScT, y: &ScT, z: &ScT) -> ScT {
    let p = b.mul_nonnative(x, y);
    b.add_nonnative(&p, z)
}

// ---- hash spent-marker helpers ----
/// 32 bytes (little-endian) of a canonical value; wired from the 8 u32 limbs of `bt` by a 32-bit
/// bit split per limb (constrains limb = sum of bits, bits boolean). Byte j of limb i is byte 4i+j.
fn bytes_of(b: &mut B, bt: &BigUintTarget) -> Vec<ByteT> {
    assert_eq!(bt.num_limbs(), 8);
    bt.limbs.iter().flat_map(|l| b.split_le(l.0, 32).chunks(8).map(|c| ByteT(c.try_into().unwrap())).collect::<Vec<_>>()).collect()
}
fn le32(v: &BigUint) -> Vec<u8> {
    let mut d = v.to_bytes_le();
    d.resize(32, 0);
    d
}
/// (SHA-256(m), BLAKE2s-256(m)) as public inputs, each digest as 8 little-endian-packed u32 words.
fn public_marker(b: &mut B, m: &[ByteT], native: &[u8], e: &mut Vec<u64>) {
    let outs = [sha256(b, m), blake2s(b, m)];
    let ds = [sha2::Sha256::digest(native).to_vec(), blake2::Blake2s256::digest(native).to_vec()];
    for (o, d) in outs.iter().zip(ds) {
        for (c, n) in o.chunks(4).zip(d.chunks(4)) {
            let w = pack_u32_le(b, c);
            b.register_public_input(w);
            e.push(u32::from_le_bytes(n.try_into().unwrap()) as u64);
        }
    }
}
fn hash_marker(b: &mut B, pw: &mut Pw) -> Vec<u64> {
    let m: Vec<u8> = (0..96).map(|_| rand::random::<u8>()).collect();
    let mt = add_virtual_bytes(b, 96);
    set_bytes(pw, &mt, &m).unwrap();
    let mut e = vec![];
    public_marker(b, &mt, &m, &mut e);
    e
}

// ---- circuits: each builds and sets the witness; returns expected public inputs ----
fn fixed_mul(b: &mut B, pw: &mut Pw) -> Vec<u64> {
    let (k, mut e) = (Sc::rand(), vec![]);
    let kt = priv_scalar(b, pw, k);
    let r = fixed_base_curve_mul_circuit::<Cv, F, D>(b, g(), &kt);
    public_point(b, &r, mul(k, g()), &mut e);
    e
}
fn fixed_mul_64(b: &mut B, pw: &mut Pw) -> Vec<u64> {
    let (a, mut e) = (rand::random::<u64>(), vec![]);
    let at = priv_amount(b, pw, a);
    let r = fixed_base_curve_mul_circuit::<Cv, F, D>(b, h(), &at);
    public_point(b, &r, mul(Sc::from_canonical_u64(a), h()), &mut e);
    e
}
fn var_mul(b: &mut B, pw: &mut Pw) -> Vec<u64> {
    let (x, i, mut e) = (Sc::rand(), rand_point(), vec![]);
    let xt = priv_scalar(b, pw, x);
    let it = priv_point(b, pw, i);
    let r = b.curve_scalar_mul_windowed(&it, &xt);
    public_point(b, &r, mul(x, i), &mut e);
    e
}
fn scalar_arith_circ(b: &mut B, pw: &mut Pw) -> Vec<u64> {
    let (x, y, z, mut e) = (Sc::rand(), Sc::rand(), Sc::rand(), vec![]);
    let (xt, yt, zt) = (priv_scalar(b, pw, x), priv_scalar(b, pw, y), priv_scalar(b, pw, z));
    let r = scalar_arith(b, &xt, &yt, &zt);
    public_scalar(b, &r, x * y + z, &mut e);
    e
}
/// C = k*G + a*H with C public; returns the amount target (for the balance check).
fn commitment_with(b: &mut B, pw: &mut Pw, a: u64, e: &mut Vec<u64>) -> ScT {
    let k = Sc::rand();
    let kt = priv_scalar(b, pw, k);
    let at = priv_amount(b, pw, a);
    let kg = fixed_base_curve_mul_circuit::<Cv, F, D>(b, g(), &kt);
    let ah = fixed_base_curve_mul_circuit::<Cv, F, D>(b, h(), &at);
    let c = b.curve_add(&kg, &ah);
    public_point(b, &c, add(mul(k, g()), mul(Sc::from_canonical_u64(a), h())), e);
    at
}
fn commitment(b: &mut B, pw: &mut Pw) -> Vec<u64> {
    let mut e = vec![];
    commitment_with(b, pw, rand::random::<u64>(), &mut e);
    e
}
/// One Carrot-style input; returns the amount target. K and C stay private, L is public.
/// `hm`: replace the private point I and L = x*I by the hash marker over x || K.x || K.y.
fn input_with(b: &mut B, pw: &mut Pw, a: u64, hm: bool, e: &mut Vec<u64>) -> ScT {
    let [kgi, ksub, kgo, kps, kto, ka] = [(); 6].map(|_| Sc::rand());
    let x = kgi * ksub + kgo;
    let y = kps * ksub + kto;
    let i = rand_point();
    let tg: Vec<ScT> = [kgi, ksub, kgo, kps, kto, ka].iter().map(|v| priv_scalar(b, pw, *v)).collect();
    let xt = scalar_arith(b, &tg[0], &tg[1], &tg[2]);
    let yt = scalar_arith(b, &tg[3], &tg[1], &tg[4]);
    let at = priv_amount(b, pw, a);
    let it = (!hm).then(|| priv_point(b, pw, i));
    // K = x*G + y*T (private)
    let xg = fixed_base_curve_mul_circuit::<Cv, F, D>(b, g(), &xt);
    let yt_pt = fixed_base_curve_mul_circuit::<Cv, F, D>(b, t(), &yt);
    let k = b.curve_add(&xg, &yt_pt);
    // C = k_a*G + a*H (private)
    let kag = fixed_base_curve_mul_circuit::<Cv, F, D>(b, g(), &tg[5]);
    let ah = fixed_base_curve_mul_circuit::<Cv, F, D>(b, h(), &at);
    let _c = b.curve_add(&kag, &ah);
    if let Some(it) = it {
        // L = x*I (public)
        let l = b.curve_scalar_mul_windowed(&it, &xt);
        public_point(b, &l, mul(x, i), e);
    } else {
        // marker over x || K.x || K.y, bytes wired from the very limbs fed to the curve gadgets
        let kn = add(mul(x, g()), mul(y, t()));
        let mut m = vec![];
        let mut mn = vec![];
        let bts = [big(b, &xt), big(b, &k.x), big(b, &k.y)];
        for (bt, v) in bts.into_iter().zip([x.to_canonical_biguint(), kn.x.to_canonical_biguint(), kn.y.to_canonical_biguint()]) {
            m.extend(bytes_of(b, &bt));
            mn.extend(le32(&v));
        }
        public_marker(b, &m, &mn, e);
    }
    at
}
fn one_input(b: &mut B, pw: &mut Pw) -> Vec<u64> {
    let mut e = vec![];
    input_with(b, pw, rand::random::<u64>(), false, &mut e);
    e
}
fn one_input_hm(b: &mut B, pw: &mut Pw) -> Vec<u64> {
    let mut e = vec![];
    input_with(b, pw, rand::random::<u64>(), true, &mut e);
    e
}
fn limbs2(b: &mut B, a: &ScT) -> Vec<U32Target> {
    let bt = big(b, a);
    assert_eq!(bt.num_limbs(), 2);
    for l in &bt.limbs {
        b.range_check(l.0, 32);
    }
    bt.limbs
}
fn tx_2in_2out(b: &mut B, pw: &mut Pw) -> Vec<u64> {
    tx_with(b, pw, false)
}
fn tx_2in_2out_hm(b: &mut B, pw: &mut Pw) -> Vec<u64> {
    tx_with(b, pw, true)
}
fn tx_with(b: &mut B, pw: &mut Pw, hm: bool) -> Vec<u64> {
    let mut e = vec![];
    // amounts: in1 + in2 = out1 + out2 + fee, all well below 2^64
    let o1 = rand::random::<u64>() >> 4;
    let o2 = rand::random::<u64>() >> 4;
    let fee = rand::random::<u64>() >> 40;
    let total = o1 + o2 + fee;
    let i1 = rand::random::<u64>() % (total + 1);
    let i2 = total - i1;
    let a_in1 = input_with(b, pw, i1, hm, &mut e);
    let a_in2 = input_with(b, pw, i2, hm, &mut e);
    let a_o1 = commitment_with(b, pw, o1, &mut e);
    let a_o2 = commitment_with(b, pw, o2, &mut e);
    // fee: public, two range-checked 32-bit limbs
    let (flo, fhi) = (b.add_virtual_u32_target(), b.add_virtual_u32_target());
    pw.set_u32_target(flo, fee as u32);
    pw.set_u32_target(fhi, (fee >> 32) as u32);
    for l in [flo, fhi] {
        b.range_check(l.0, 32);
        b.register_public_input(l.0);
        e.push(pw_val(pw, l));
    }
    // 96-bit integer equality of the two sums, limb sums with carries
    let (i1l, i2l, o1l, o2l) = (limbs2(b, &a_in1), limbs2(b, &a_in2), limbs2(b, &a_o1), limbs2(b, &a_o2));
    let (lo_in, c_in) = b.add_many_u32(&[i1l[0], i2l[0]]);
    let (hi_in, d_in) = b.add_many_u32(&[i1l[1], i2l[1], c_in]);
    let (lo_out, c_out) = b.add_many_u32(&[o1l[0], o2l[0], flo]);
    let (hi_out, d_out) = b.add_many_u32(&[o1l[1], o2l[1], fhi, c_out]);
    b.connect_u32(lo_in, lo_out);
    b.connect_u32(hi_in, hi_out);
    b.connect_u32(d_in, d_out);
    e
}
fn pw_val(pw: &Pw, l: U32Target) -> u64 {
    use plonky2::iop::witness::Witness;
    pw.get_target(l.0).to_canonical_u64()
}

type Circ = fn(&mut B, &mut Pw) -> Vec<u64>;

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let arg = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned();
    let out = arg("--out").unwrap_or_else(|| "results.json".into());
    let runs: usize = arg("--prove-runs").map_or(3, |s| s.parse().unwrap());

    let mut config = CircuitConfig::standard_ecc_config();
    config.zero_knowledge = true;
    let cfg_json = json!({
        "name": "standard_ecc_config + zero_knowledge",
        "num_wires": config.num_wires,
        "num_routed_wires": config.num_routed_wires,
        "security_bits": config.security_bits,
        "zero_knowledge": config.zero_knowledge,
    });

    let circuits: [(&str, Circ, Option<&str>); 10] = [
        ("fixed_mul", fixed_mul, None),
        ("fixed_mul_64", fixed_mul_64, Some("64-bit amount passed as a 2-limb non-native scalar; fixed-base gadget runs 16 4-bit windows (not 64); limbs range-checked to 32 bits by the window split")),
        ("var_mul", var_mul, None),
        ("scalar_arith", scalar_arith_circ, None),
        ("commitment", commitment, None),
        ("one_input", one_input, None),
        ("tx_2in_2out", tx_2in_2out, None),
        ("hash_marker", hash_marker, Some("SHA-256 and BLAKE2s-256 of 96 private bytes; no curve work")),
        ("one_input_hm", one_input_hm, Some("one_input without I and L; marker over x||K.x||K.y (little-endian limbs) wired from the same limb targets via 32-bit splits; K.x/K.y/x limbs are not range-checked beyond that split; marker input limbs are not checked canonical (below p / below n)")),
        ("tx_2in_2out_hm", tx_2in_2out_hm, Some("two one_input_hm; see one_input_hm note")),
    ];

    let mut res = serde_json::Map::new();
    for (name, f, note) in circuits {
        let mut b = B::new(config.clone());
        let mut pw = Pw::new();
        let expected = f(&mut b, &mut pw);
        let gates = b.num_gates();
        let t0 = Instant::now();
        let data = b.build::<Cfg>();
        let build_ms = t0.elapsed().as_secs_f64() * 1e3;
        let (mut prove_ms, mut verify_ms, mut size) = (vec![], vec![], 0);
        for _ in 0..runs {
            let t0 = Instant::now();
            let proof = data.prove(pw.clone())?;
            prove_ms.push(t0.elapsed().as_secs_f64() * 1e3);
            let got: Vec<u64> = proof.public_inputs.iter().map(|x| x.to_canonical_u64()).collect();
            anyhow::ensure!(got == expected, "{name}: public inputs differ from native computation");
            size = proof.to_bytes().len();
            let t0 = Instant::now();
            data.verify(proof)?;
            verify_ms.push(t0.elapsed().as_secs_f64() * 1e3);
        }
        let mean = |v: &[f64]| v.iter().sum::<f64>() / v.len().max(1) as f64;
        println!(
            "{name}: gates_before_padding={gates} degree_bits={} build_ms={build_ms:.0} prove_ms_mean={:.0} verify_ms_mean={:.1} proof_bytes={size}",
            data.common.degree_bits(), mean(&prove_ms), mean(&verify_ms)
        );
        res.insert(name.into(), json!({
            "gates_before_padding": gates,
            "degree_bits": data.common.degree_bits(),
            "build_ms": build_ms,
            "prove_ms": prove_ms,
            "verify_ms": verify_ms,
            "proof_bytes": size,
            "num_public_inputs": expected.len(),
            "note": note,
        }));
    }
    res.insert("plonky2_version".into(), PLONKY2_VERSION.into());
    res.insert("curve".into(), "secp256k1 (stand-in)".into());
    res.insert("threads".into(), rayon::current_num_threads().into());
    res.insert("config".into(), cfg_json);
    std::fs::write(&out, serde_json::to_string_pretty(&res)?)?;
    Ok(())
}
