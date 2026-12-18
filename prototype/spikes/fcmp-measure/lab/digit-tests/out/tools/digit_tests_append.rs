
// ---------------------------------------------------------------------------------------------
// fcmp-digit-tests (lab test only). Flips global knobs: run alone, by name, with --ignored and
// --test-threads=1 (`cargo test digit_tests -- --ignored --nocapture --test-threads=1`).
// ---------------------------------------------------------------------------------------------

type DigitFq = <Ed25519 as Ciphersuite>::F;
type DigitFp = <Selene as Ciphersuite>::F;
// A little-endian 320-bit unsigned integer
type DigitBig = [u64; 5];

const DIGIT_NUM_BITS: usize = 253;
// The fix zeroes d_i for i >= K. K is the largest value with NUM_BITS * 2^(K-1) < q/2.
const DIGIT_K: usize = 244;

fn digit_big_from_le(bytes: &[u8]) -> DigitBig {
  assert!(bytes.len() <= 40);
  let mut res = [0u64; 5];
  for (i, b) in bytes.iter().enumerate() {
    res[i / 8] |= u64::from(*b) << (8 * (i % 8));
  }
  res
}

fn digit_big_to_le32(big: &DigitBig) -> [u8; 32] {
  assert_eq!(big[4], 0, "value does not fit in 256 bits");
  let mut res = [0u8; 32];
  for (i, b) in res.iter_mut().enumerate() {
    *b = u8::try_from((big[i / 8] >> (8 * (i % 8))) & 0xff).unwrap();
  }
  res
}

fn digit_big_add(a: &DigitBig, b: &DigitBig) -> DigitBig {
  let mut res = [0u64; 5];
  let mut carry = 0u128;
  for i in 0 .. 5 {
    let sum = u128::from(a[i]) + u128::from(b[i]) + carry;
    res[i] = u64::try_from(sum & u128::from(u64::MAX)).unwrap();
    carry = sum >> 64;
  }
  assert_eq!(carry, 0, "320-bit overflow");
  res
}

// a - b, for a >= b
fn digit_big_sub(a: &DigitBig, b: &DigitBig) -> DigitBig {
  assert!(digit_big_cmp(a, b) != core::cmp::Ordering::Less);
  let mut res = [0u64; 5];
  let mut borrow = 0u64;
  for i in 0 .. 5 {
    let (d1, b1) = a[i].overflowing_sub(b[i]);
    let (d2, b2) = d1.overflowing_sub(borrow);
    res[i] = d2;
    borrow = u64::from(b1) + u64::from(b2);
  }
  assert_eq!(borrow, 0);
  res
}

// d * 2^shift
fn digit_big_shifted(d: u64, shift: usize) -> DigitBig {
  let limb = shift / 64;
  let wide = u128::from(d) << (shift % 64);
  let mut res = [0u64; 5];
  res[limb] = u64::try_from(wide & u128::from(u64::MAX)).unwrap();
  let high = u64::try_from(wide >> 64).unwrap();
  if high != 0 {
    res[limb + 1] = high;
  }
  res
}

fn digit_big_cmp(a: &DigitBig, b: &DigitBig) -> core::cmp::Ordering {
  for i in (0 .. 5).rev() {
    let ord = a[i].cmp(&b[i]);
    if ord != core::cmp::Ordering::Equal {
      return ord;
    }
  }
  core::cmp::Ordering::Equal
}

fn digit_big_bit(big: &DigitBig, i: usize) -> bool {
  ((big[i / 64] >> (i % 64)) & 1) == 1
}

fn digit_big_hex(big: &DigitBig) -> String {
  if big[4] == 0 {
    format!("{:016x}{:016x}{:016x}{:016x}", big[3], big[2], big[1], big[0])
  } else {
    format!("{:x}{:016x}{:016x}{:016x}{:016x}", big[4], big[3], big[2], big[1], big[0])
  }
}

// The field's modulus, as an integer
fn digit_modulus<F: PrimeField>() -> DigitBig {
  digit_big_add(&digit_big_from_le((-F::ONE).to_repr().as_ref()), &[1, 0, 0, 0, 0])
}

fn digit_f_le<F: PrimeField>(f: &F) -> [u8; 32] {
  let mut res = [0u8; 32];
  res.copy_from_slice(f.to_repr().as_ref());
  res
}

// sum 2^i d_i, as an exact integer
fn digit_value(digits: &[u64]) -> DigitBig {
  let mut res = [0u64; 5];
  for (i, d) in digits.iter().enumerate() {
    res = digit_big_add(&res, &digit_big_shifted(*d, i));
  }
  res
}

// sum 2^i d_i, in a field
fn digit_value_in_field<F: PrimeField>(digits: &[u64]) -> F {
  let mut res = F::ZERO;
  let mut pow = F::ONE;
  for d in digits {
    res += pow * F::from(*d);
    pow = pow.double();
  }
  res
}

// Digits for the INTEGER `s`: the binary form of s, with weight moved downwards
// (2^(i+1) -> 2 * 2^i, always from the highest non-zero digit, as the library does) until the
// digit sum is NUM_BITS. Bits at or above NUM_BITS are first folded onto the top digit.
fn digit_vector_for_integer(s: &DigitBig) -> Vec<u64> {
  assert_eq!(s[4], 0);
  let mut digits = vec![0u64; DIGIT_NUM_BITS];
  for i in 0 .. 256 {
    if digit_big_bit(s, i) {
      if i < DIGIT_NUM_BITS {
        digits[i] += 1;
      } else {
        digits[DIGIT_NUM_BITS - 1] += 1u64 << (i - (DIGIT_NUM_BITS - 1));
      }
    }
  }
  let target = u64::try_from(DIGIT_NUM_BITS).unwrap();
  let mut sum: u64 = digits.iter().sum();
  assert!(sum <= target, "binary form already has a digit sum above NUM_BITS");
  while sum < target {
    let i = (1 .. DIGIT_NUM_BITS)
      .rev()
      .find(|i| digits[*i] != 0)
      .expect("no weight left to move down");
    digits[i] -= 1;
    digits[i - 1] += 2;
    sum += 1;
  }
  digits
}

fn digit_vector_hex(digits: &[u64]) -> String {
  digits.iter().map(|d| format!("{d:x}")).collect::<Vec<_>>().join(",")
}

fn digit_top_index(digits: &[u64]) -> usize {
  (0 .. digits.len()).rev().find(|i| digits[*i] != 0).unwrap()
}

fn digit_output_blinds(
  G: <Ed25519 as Ciphersuite>::G,
  T: <Ed25519 as Ciphersuite>::G,
  U: <Ed25519 as Ciphersuite>::G,
  V: <Ed25519 as Ciphersuite>::G,
  scalars: &[DigitFq; 4],
) -> OutputBlinds<<Ed25519 as Ciphersuite>::G> {
  OutputBlinds::new(
    OBlind::new(T, ScalarDecomposition::new(scalars[0]).unwrap()).unwrap(),
    IBlind::new(U, V, ScalarDecomposition::new(scalars[1]).unwrap()).unwrap(),
    IBlindBlind::new(T, ScalarDecomposition::new(scalars[2]).unwrap()).unwrap(),
    CBlind::new(G, ScalarDecomposition::new(scalars[3]).unwrap()).unwrap(),
  )
}

fn digit_panic_message(payload: &(dyn core::any::Any + Send)) -> String {
  if let Some(s) = payload.downcast_ref::<&str>() {
    (*s).to_string()
  } else if let Some(s) = payload.downcast_ref::<String>() {
    s.clone()
  } else {
    "non-string panic payload".to_string()
  }
}

struct DigitCtx {
  G: <Ed25519 as Ciphersuite>::G,
  T: <Ed25519 as Ciphersuite>::G,
  U: <Ed25519 as Ciphersuite>::G,
  V: <Ed25519 as Ciphersuite>::G,
  params: FcmpParams<MoneroCurves>,
  paths: Vec<Path<MoneroCurves>>,
  root: TreeRoot<Selene, Helios>,
  layers: usize,
  blind_scalars: Vec<[DigitFq; 4]>,
  // The public input tuples of the first case, to check every case has the same public statement
  first_inputs: Option<Vec<Input<DigitFp>>>,
  summary: Vec<String>,
}

// Prove and verify one case. Never panics on an unexpected outcome: the outcome is the result.
fn digit_run_case(ctx: &mut DigitCtx, name: &str, expect_accept: bool, cfg: &DigitTest) {
  use std::panic::{catch_unwind, AssertUnwindSafe};

  eprintln!(
    "DIGIT_CASE begin name={name} digits={} fractional={} fix_k={:?} v_pub={}",
    if cfg.digits.is_some() { "caller-chosen" } else { "library" },
    cfg.fractional,
    cfg.fix_k,
    cfg.v_pub.map(|v| format!("0x{}", f_hex(&f_from_le::<DigitFp>(&v)))).unwrap_or("none".into()),
  );
  *DIGIT_TEST.lock().unwrap() = Some(cfg.clone());

  let paths = ctx
    .paths
    .iter()
    .map(|path| Path {
      output: path.output,
      leaves: path.leaves.clone(),
      curve_2_layers: path.curve_2_layers.clone(),
      curve_1_layers: path.curve_1_layers.clone(),
    })
    .collect::<Vec<_>>();
  let output_blinds = ctx
    .blind_scalars
    .iter()
    .map(|scalars| digit_output_blinds(ctx.G, ctx.T, ctx.U, ctx.V, scalars))
    .collect::<Vec<_>>();
  let mut inputs = vec![];
  for (path, output_blinds) in paths.iter().zip(&output_blinds) {
    inputs.push(output_blinds.blind(&path.output).unwrap());
  }
  if let Some(first_inputs) = &ctx.first_inputs {
    assert!(first_inputs == &inputs, "harness error: public inputs differ between cases");
  } else {
    ctx.first_inputs = Some(inputs.clone());
  }
  let blinded = blind_branches(&ctx.params, Branches::new(paths).unwrap(), output_blinds);

  let params = &ctx.params;
  let built = catch_unwind(AssertUnwindSafe(|| Fcmp::prove(&mut OsRng, params, blinded)));
  let (built_str, proof) = match built {
    Ok(Ok(proof)) => ("yes".to_string(), Some(proof)),
    Ok(Err(e)) => (format!("no (prover returned Err({e:?}))"), None),
    Err(payload) => {
      (format!("no (prover panicked: {})", digit_panic_message(payload.as_ref())), None)
    }
  };

  let (accepted, verify_str) = if let Some(proof) = proof {
    let mut verifier_1 = generalized_bulletproofs::Generators::batch_verifier();
    let mut verifier_2 = generalized_bulletproofs::Generators::batch_verifier();
    let res = catch_unwind(AssertUnwindSafe(|| {
      proof.verify(
        &mut OsRng,
        &mut verifier_1,
        &mut verifier_2,
        params,
        ctx.root,
        ctx.layers,
        &inputs,
      )
    }));
    match res {
      Ok(Ok(())) => {
        let batch_1 = params.curve_1_generators.verify(verifier_1);
        let batch_2 = params.curve_2_generators.verify(verifier_2);
        (
          Some(batch_1 && batch_2),
          format!(
            "{} (verify()=Ok batch_c1={batch_1} batch_c2={batch_2})",
            if batch_1 && batch_2 { "ACCEPTED" } else { "REJECTED" }
          ),
        )
      }
      Ok(Err(e)) => (Some(false), format!("REJECTED (verify()=Err({e:?}))")),
      Err(payload) => (
        Some(false),
        format!("REJECTED (verify() panicked: {})", digit_panic_message(payload.as_ref())),
      ),
    }
  } else {
    (None, "not run (no proof)".to_string())
  };

  *DIGIT_TEST.lock().unwrap() = None;

  // "not built" counts as the expected outcome where a rejection was expected
  let as_expected = accepted.unwrap_or(false) == expect_accept;
  let line = format!(
    "DIGIT_RESULT name={name} built={built_str} verify={verify_str} expected={} as_expected={}",
    if expect_accept { "accept" } else { "reject-or-not-built" },
    if as_expected { "yes" } else { "NO" },
  );
  eprintln!("{line}");
  ctx.summary.push(line);
}

#[test]
#[ignore]
fn digit_tests() {
  use core::{cmp::Ordering, sync::atomic::Ordering::Relaxed};

  assert_eq!(usize::try_from(DigitFq::NUM_BITS).unwrap(), DIGIT_NUM_BITS);
  assert_eq!(
    <<Ed25519Params as DiscreteLogParameter>::ScalarBits as generic_array::typenum::Unsigned>::USIZE,
    DIGIT_NUM_BITS
  );

  let q = digit_modulus::<DigitFq>();
  let p = digit_modulus::<DigitFp>();
  eprintln!("DIGIT_PARAM NUM_BITS={DIGIT_NUM_BITS}");
  eprintln!("DIGIT_PARAM q=0x{} (scalar field of the leaf curve, Ed25519)", digit_big_hex(&q));
  eprintln!("DIGIT_PARAM p=0x{} (circuit field, scalar field of Selene)", digit_big_hex(&p));

  // K: NUM_BITS * 2^(K-1) < q/2, which over the integers is NUM_BITS * 2^K < q. K is maximal.
  let num_bits_u64 = u64::try_from(DIGIT_NUM_BITS).unwrap();
  let bound_k = digit_big_shifted(num_bits_u64, DIGIT_K);
  let bound_k_plus_1 = digit_big_shifted(num_bits_u64, DIGIT_K + 1);
  assert_eq!(digit_big_cmp(&bound_k, &q), Ordering::Less);
  assert_eq!(digit_big_cmp(&bound_k_plus_1, &q), Ordering::Greater);
  eprintln!(
    "DIGIT_PARAM K={DIGIT_K} checked: NUM_BITS*2^K=0x{} < q (so NUM_BITS*2^(K-1) < q/2), and \
     NUM_BITS*2^(K+1)=0x{} > q (K is the largest such value)",
    digit_big_hex(&bound_k),
    digit_big_hex(&bound_k_plus_1)
  );

  // x: random below 2^(K-1), or DIGIT_TEST_X (64 hex digits, big-endian) to repeat a run
  let x_bytes = if let Ok(hex) = std::env::var("DIGIT_TEST_X") {
    let hex = hex.trim().trim_start_matches("0x").to_string();
    assert_eq!(hex.len(), 64, "DIGIT_TEST_X must be 64 hex digits");
    let mut bytes = [0u8; 32];
    for i in 0 .. 32 {
      bytes[31 - i] = u8::from_str_radix(&hex[(2 * i) .. ((2 * i) + 2)], 16).unwrap();
    }
    bytes
  } else {
    let mut bytes = [0u8; 32];
    OsRng.fill_bytes(&mut bytes);
    // Keep bits 0 ..= 242
    bytes[31] = 0;
    bytes[30] &= 0x07;
    bytes
  };
  let x = digit_big_from_le(&x_bytes);
  assert_eq!(digit_big_cmp(&x, &digit_big_shifted(1, DIGIT_K - 1)), Ordering::Less);
  assert_eq!(digit_big_cmp(&x, &digit_big_shifted(num_bits_u64, 0)), Ordering::Greater);
  let x_fq = f_from_le::<DigitFq>(&x_bytes);
  let x_fp = f_from_le::<DigitFp>(&x_bytes);
  eprintln!("DIGIT_VALUE x=0x{} (x < 2^(K-1) = 2^{})", digit_big_hex(&x), DIGIT_K - 1);

  // Honest digits: the library's decomposition
  let honest = ScalarDecomposition::new(x_fq).unwrap().decomposition().to_vec();
  assert_eq!(honest.len(), DIGIT_NUM_BITS);
  assert_eq!(honest.iter().sum::<u64>(), num_bits_u64);
  assert_eq!(digit_big_cmp(&digit_value(&honest), &x), Ordering::Equal);
  assert!(digit_value_in_field::<DigitFp>(&honest) == x_fp);
  eprintln!(
    "DIGIT_VALUE honest_digits: digit_sum={} top_nonzero_index={} integer_value=x",
    honest.iter().sum::<u64>(),
    digit_top_index(&honest)
  );
  eprintln!("DIGIT_VALUE honest_digits_hex_d0_first=[{}]", digit_vector_hex(&honest));

  // Test 1 digits: the INTEGER S = x + q
  let s_int = digit_big_add(&x, &q);
  let malleated = digit_vector_for_integer(&s_int);
  assert_eq!(malleated.len(), DIGIT_NUM_BITS);
  assert_eq!(malleated.iter().sum::<u64>(), num_bits_u64);
  // sum 2^i d_i = x + q exactly, over the integers
  assert_eq!(digit_big_cmp(&digit_value(&malleated), &s_int), Ordering::Equal);
  // The same scalar as x in the scalar field
  assert!(digit_value_in_field::<DigitFq>(&malleated) == x_fq);
  // v = S mod p
  let mut s_mod_p = s_int;
  while digit_big_cmp(&s_mod_p, &p) != Ordering::Less {
    s_mod_p = digit_big_sub(&s_mod_p, &p);
  }
  let v_malleated = f_from_le::<DigitFp>(&digit_big_to_le32(&s_mod_p));
  assert!(digit_value_in_field::<DigitFp>(&malleated) == v_malleated);
  assert!(v_malleated != x_fp);
  eprintln!("DIGIT_VALUE S=x+q=0x{} (integer)", digit_big_hex(&s_int));
  eprintln!("DIGIT_VALUE v_control=x mod p=0x{}", f_hex(&x_fp));
  eprintln!("DIGIT_VALUE v_test1=S mod p=0x{}", f_hex(&v_malleated));
  eprintln!(
    "DIGIT_VALUE test1_digits: digit_sum={} top_nonzero_index={} integer_value=x+q \
     value_mod_q=x value_mod_p=v_test1",
    malleated.iter().sum::<u64>(),
    digit_top_index(&malleated)
  );
  eprintln!("DIGIT_VALUE test1_digits_hex_d0_first=[{}]", digit_vector_hex(&malleated));

  // The membership instance: 2 inputs, 8 layers, the same for every case
  let layers = 8;
  let (G, T, U, V, params) = random_params(8);
  let (paths, root) = random_paths(&params, layers, 2);
  let mut blind_scalars = vec![];
  for _ in 0 .. paths.len() {
    blind_scalars.push([
      DigitFq::random(&mut OsRng),
      DigitFq::random(&mut OsRng),
      DigitFq::random(&mut OsRng),
      DigitFq::random(&mut OsRng),
    ]);
  }

  // The extra opening's public point: X with X + x G = t T (incomplete_add_pub(X, x G, t T))
  let (_s, t) = measure_scalars::<MoneroCurves>();
  let X = <Ed25519 as Ciphersuite>::G::to_xy((T * t) - (G * x_fq)).unwrap();
  let x_pub = (digit_f_le(&X.0), digit_f_le(&X.1));
  eprintln!("DIGIT_VALUE X.x=0x{} X.y=0x{} (public, the same for every case)", f_hex(&X.0), f_hex(&X.1));

  MEASURE_MODE.store(1, Relaxed);
  EXTRA_ROWS.store(19, Relaxed);

  let mut ctx = DigitCtx {
    G,
    T,
    U,
    V,
    params,
    paths,
    root,
    layers,
    blind_scalars,
    first_inputs: None,
    summary: vec![],
  };

  let base = DigitTest { s: x_bytes, x_pub, digits: None, fractional: false, fix_k: None, v_pub: None };
  let v_x = Some(digit_f_le(&x_fp));
  let v_x_plus_1 = Some(digit_f_le(&(x_fp + DigitFp::ONE)));
  let v_s = Some(digit_f_le(&v_malleated));
  let mal = Some(malleated.clone());

  // Control
  digit_run_case(&mut ctx, "control", true, &base);
  // The same, with v pinned to a public constant (harness addition, see REPORT.md)
  digit_run_case(&mut ctx, "control_vpub_x", true, &DigitTest { v_pub: v_x, ..base.clone() });
  // Harness sanity: honest digits cannot open to a wrong public v
  digit_run_case(&mut ctx, "sanity_honest_vpub_x_plus_1", false, &DigitTest { v_pub: v_x_plus_1, ..base.clone() });
  digit_run_case(&mut ctx, "sanity_honest_vpub_x_plus_q", false, &DigitTest { v_pub: v_s, ..base.clone() });

  // Test 1: digits for the integer x + q
  digit_run_case(&mut ctx, "test1_malleated", true, &DigitTest { digits: mal.clone(), ..base.clone() });
  digit_run_case(
    &mut ctx,
    "test1_malleated_vpub_x_plus_q",
    true,
    &DigitTest { digits: mal.clone(), v_pub: v_s, ..base.clone() },
  );

  // Test 1b: the fix, d_i = 0 for i >= K
  let fix = Some(DIGIT_K);
  digit_run_case(&mut ctx, "test1b_control_fix", true, &DigitTest { fix_k: fix, ..base.clone() });
  digit_run_case(
    &mut ctx,
    "test1b_control_fix_vpub_x",
    true,
    &DigitTest { fix_k: fix, v_pub: v_x, ..base.clone() },
  );
  digit_run_case(
    &mut ctx,
    "test1b_malleated_fix",
    false,
    &DigitTest { digits: mal.clone(), fix_k: fix, ..base.clone() },
  );
  digit_run_case(
    &mut ctx,
    "test1b_malleated_fix_vpub_x_plus_q",
    false,
    &DigitTest { digits: mal, fix_k: fix, v_pub: v_s, ..base.clone() },
  );

  // Test 2: d_0 + 1/2, d_1 - 1/4 in the field, honest divisor
  digit_run_case(&mut ctx, "test2_fractional", false, &DigitTest { fractional: true, ..base.clone() });

  MEASURE_MODE.store(0, Relaxed);
  EXTRA_ROWS.store(0, Relaxed);

  eprintln!("DIGIT_SUMMARY begin");
  for line in &ctx.summary {
    eprintln!("{line}");
  }
  eprintln!("DIGIT_SUMMARY end cases={}", ctx.summary.len());
}
