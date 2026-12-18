
// ---------------------------------------------------------------------------------------------
// fcmp-digit-tests-obs2 (lab test only): zkSecurity's "Observation 2" (P = -2^j G, d_j = -1,
// D = 1) in the scalar and the amount shapes, a control, three edge cases and a table check.
// Run alone, by name, with --ignored and --test-threads=1.
// ---------------------------------------------------------------------------------------------

type Obs2Point = <Ed25519 as Ciphersuite>::G;

#[derive(Clone)]
enum Obs2Divisor {
  // The constant polynomial 1, written as the library's own `line` writes it for two identity
  // points (crypto/divisors/src/lib.rs:83-87): x coefficient 0, constant term 1
  ConstOneLiteral,
  // x + z. The tape has no slot for the x coefficient (it is the constant 1 in the circuit), so
  // this is every divisor slot 0 except the constant term z
  XPlus(DigitFp),
  // A polynomial made by the library
  Library(ec_divisors::Poly<DigitFp>),
}

fn obs2_fp_list(values: &[DigitFp]) -> Vec<[u8; 32]> {
  values.iter().map(digit_f_le).collect()
}

fn obs2_short_hex(value: &DigitFp) -> String {
  let hex = f_hex(value);
  let hex = hex.trim_start_matches('0');
  if hex.is_empty() {
    "0".to_string()
  } else {
    hex.to_string()
  }
}

// sum 2^i d_i in the circuit field
fn obs2_value(digits: &[DigitFp]) -> DigitFp {
  let mut res = DigitFp::ZERO;
  let mut pow = DigitFp::ONE;
  for digit in digits {
    res += pow * *digit;
    pow = pow.double();
  }
  res
}

fn obs2_log_case(
  name: &str,
  shape: &str,
  point_desc: &str,
  digits: &[DigitFp],
  digits_source: &str,
  divisor_desc: &str,
  fix: bool,
  brief_expects: &str,
) {
  let mut two_64 = DigitFp::ONE;
  for _ in 0 .. 64 {
    two_64 = two_64.double();
  }
  let v = obs2_value(digits);
  let nonzero = digits
    .iter()
    .enumerate()
    .filter(|(_, digit)| **digit != DigitFp::ZERO)
    .map(|(i, digit)| format!("{i}:{}", obs2_short_hex(digit)))
    .collect::<Vec<_>>();
  let minus_one = -DigitFp::ONE;
  eprintln!(
    "OBS2_CASE name={name} shape={shape} P=\"{point_desc}\" digits_source=\"{digits_source}\" \
     divisor=\"{divisor_desc}\" fix={} brief_expects=\"{brief_expects}\" nonzero_digit_count={} \
     digits_equal_to_minus_one={} v=0x{} v_minus_2^64=0x{}",
    if fix { "d_i=0 for i>=65" } else { "none" },
    nonzero.len(),
    digits.iter().filter(|digit| **digit == minus_one).count(),
    f_hex(&v),
    f_hex(&(v - two_64)),
  );
  eprintln!("OBS2_DIGITS name={name} nonzero_index:hex=[{}]", nonzero.join(","));
}

// A claim set by hand: the point P, digits as circuit-field elements, and a divisor polynomial
#[allow(clippy::too_many_arguments)]
fn obs2_run_raw(
  ctx: &mut DigitCtx,
  name: &str,
  amount_shape: bool,
  point: Obs2Point,
  point_desc: &str,
  nonzero_digits: &[(usize, DigitFp)],
  divisor: &Obs2Divisor,
  fix: bool,
  brief_expects: &str,
  expect_accept: bool,
) {
  let mut digits = vec![DigitFp::ZERO; DIGIT_NUM_BITS];
  for (i, digit) in nonzero_digits {
    digits[*i] = *digit;
  }

  let (divisor_desc, divisor_y, divisor_yx, divisor_x, divisor_zero) = match divisor {
    Obs2Divisor::ConstOneLiteral => (
      "the constant 1 (x coefficient 0, constant term 1), handed to the library's tape".to_string(),
      vec![DigitFp::ZERO],
      vec![],
      vec![DigitFp::ZERO],
      DigitFp::ONE,
    ),
    Obs2Divisor::XPlus(z) => (
      format!(
        "every divisor slot 0 except the constant term 0x{}; the circuit reads x + 0x{}",
        obs2_short_hex(z),
        obs2_short_hex(z)
      ),
      vec![],
      vec![],
      vec![DigitFp::ONE],
      *z,
    ),
    Obs2Divisor::Library(poly) => (
      "made by the library (see the case)".to_string(),
      poly.y_coefficients.to_vec(),
      poly.yx_coefficients.iter().map(|row| row.to_vec()).collect::<Vec<_>>(),
      poly.x_coefficients.to_vec(),
      poly.zero_coefficient,
    ),
  };

  // Scalar shape: the fixed t of fcmp-digit-tests. Amount shape: a fresh random mask
  let (_s, fixed_t) = measure_scalars::<MoneroCurves>();
  let (t, t_cfg) = if amount_shape {
    let k = DigitFq::random(&mut OsRng);
    (k, Some(digit_f_le(&k)))
  } else {
    (fixed_t, None)
  };
  // The harness asserts X + P = t T
  let X = Obs2Point::to_xy((ctx.T * t) - point).unwrap();
  let point_xy = Obs2Point::to_xy(point).unwrap();

  obs2_log_case(
    name,
    if amount_shape { "amount" } else { "scalar" },
    point_desc,
    &digits,
    "set by hand",
    &divisor_desc,
    fix,
    brief_expects,
  );

  let cfg = DigitTest {
    s: [0; 32],
    t: t_cfg,
    x_pub: (digit_f_le(&X.0), digit_f_le(&X.1)),
    digits: None,
    fractional: false,
    fix_k: if fix { Some(AMOUNT_FIX_K) } else { None },
    v_pub: None,
    raw: Some(RawClaim {
      point: (digit_f_le(&point_xy.0), digit_f_le(&point_xy.1)),
      digits: obs2_fp_list(&digits),
      divisor_y: obs2_fp_list(&divisor_y),
      divisor_yx: divisor_yx.iter().map(|row| obs2_fp_list(row)).collect(),
      divisor_x: obs2_fp_list(&divisor_x),
      divisor_zero: digit_f_le(&divisor_zero),
    }),
  };
  digit_run_case(ctx, name, expect_accept, &cfg);
}

// A claim made by the library's own builder for `scalar` (or, with `chosen`, by the builder's
// divisor code for caller-chosen integer digits)
#[allow(clippy::too_many_arguments)]
fn obs2_run_library(
  ctx: &mut DigitCtx,
  name: &str,
  amount_shape: bool,
  scalar: DigitFq,
  point_desc: &str,
  chosen: Option<Vec<u64>>,
  brief_expects: &str,
  expect_accept: bool,
) {
  let (digits_u64, source) = match &chosen {
    Some(digits) => (digits.clone(), "caller-chosen integers, divisor by the library"),
    None => (
      ScalarDecomposition::new(scalar).unwrap().decomposition().to_vec(),
      "the library's own decomposition",
    ),
  };
  let digits = digits_u64.iter().map(|digit| DigitFp::from(*digit)).collect::<Vec<_>>();

  let (_s, fixed_t) = measure_scalars::<MoneroCurves>();
  let (t, t_cfg) = if amount_shape {
    let k = DigitFq::random(&mut OsRng);
    (k, Some(digit_f_le(&k)))
  } else {
    (fixed_t, None)
  };
  let X = Obs2Point::to_xy((ctx.T * t) - (ctx.G * scalar)).unwrap();

  obs2_log_case(
    name,
    if amount_shape { "amount" } else { "scalar" },
    point_desc,
    &digits,
    source,
    "made by the library's scalar_mul_divisor",
    false,
    brief_expects,
  );
  eprintln!(
    "OBS2_LIBRARY name={name} digit_sum={} max_digit={} top_nonzero_index={} integer_value=0x{}",
    digits_u64.iter().sum::<u64>(),
    digits_u64.iter().max().unwrap(),
    digit_top_index(&digits_u64),
    digit_big_hex(&digit_value(&digits_u64)),
  );

  let cfg = DigitTest {
    s: digit_f_le(&scalar),
    t: t_cfg,
    x_pub: (digit_f_le(&X.0), digit_f_le(&X.1)),
    digits: chosen,
    fractional: false,
    fix_k: None,
    v_pub: None,
    raw: None,
  };
  digit_run_case(ctx, name, expect_accept, &cfg);
}

#[test]
#[ignore]
fn digit_obs2_cases() {
  use core::sync::atomic::Ordering::Relaxed;

  // Print every panic's location on one line; the prover's panics are caught and reported
  std::panic::set_hook(Box::new(|info| {
    let location = info
      .location()
      .map(|location| format!("{}:{}:{}", location.file(), location.line(), location.column()))
      .unwrap_or("unknown".to_string());
    let message = digit_panic_message(info.payload());
    eprintln!("OBS2_PANIC location={location} message=\"{message}\"");
  }));

  assert_eq!(usize::try_from(DigitFq::NUM_BITS).unwrap(), DIGIT_NUM_BITS);
  let order = digit_modulus::<DigitFq>();
  let field = digit_modulus::<DigitFp>();
  eprintln!("OBS2_PARAM NUM_BITS={DIGIT_NUM_BITS} fix (amount shape): d_i=0 for i>={AMOUNT_FIX_K}");
  eprintln!(
    "OBS2_PARAM circuit_field=0x{} (the brief's q; called p in the two earlier reports)",
    digit_big_hex(&field)
  );
  eprintln!(
    "OBS2_PARAM group_order=0x{} (Ed25519's prime order; the brief's p; called q in the two \
     earlier reports)",
    digit_big_hex(&order)
  );
  let minus_one = -DigitFp::ONE;
  eprintln!("OBS2_PARAM minus_one=0x{} (the circuit-field element -1)", f_hex(&minus_one));

  // The membership instance: 1 input, 8 layers, the same for every case
  let layers = 8;
  let (G, T, U, V, params) = random_params(2);
  let (paths, root) = random_paths(&params, layers, 1);
  let blind_scalars = vec![[
    DigitFq::random(&mut OsRng),
    DigitFq::random(&mut OsRng),
    DigitFq::random(&mut OsRng),
    DigitFq::random(&mut OsRng),
  ]];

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

  // 2^j G, the table entry j of the digit-tied generator
  let table_entry = |j: usize| {
    let mut point = G;
    for _ in 0 .. j {
      point = point.double();
    }
    point
  };
  let two_pow = |j: usize| {
    let mut scalar = DigitFq::ONE;
    for _ in 0 .. j {
      scalar = scalar.double();
    }
    scalar
  };
  let literal = Obs2Divisor::ConstOneLiteral;
  let slots_one = Obs2Divisor::XPlus(DigitFp::ONE);

  // Harness sanity (not in the brief): honest values through the by-hand path. The library's own
  // digits and divisor for a scalar, handed over as field elements and coefficient lists, must be
  // accepted; otherwise a rejection of a by-hand case would say nothing
  let mut by_hand_honest = |name: &str, amount_shape: bool, scalar: DigitFq, desc: &str, fix: bool| {
    let decomposition = ScalarDecomposition::new(scalar).unwrap();
    let digits = decomposition
      .decomposition()
      .iter()
      .enumerate()
      .filter(|(_, digit)| **digit != 0)
      .map(|(i, digit)| (i, DigitFp::from(*digit)))
      .collect::<Vec<_>>();
    let divisor = decomposition.scalar_mul_divisor(G).normalize_x_coefficient().unwrap();
    obs2_run_raw(&mut ctx, name, amount_shape, G * scalar, desc, &digits, &Obs2Divisor::Library(divisor), fix, "none (harness sanity)", true);
  };
  by_hand_honest("sanity_by_hand_honest_scalar", false, -DigitFq::ONE, "-2^0 G = (order - 1) G, honest digits and divisor", false);
  by_hand_honest("sanity_by_hand_honest_amount", true, two_pow(64) + DigitFq::from(5u64), "(2^64 + 5) G, honest digits and divisor", true);

  // Case 1: Observation 2, scalar shape. P = -2^j G, d_j = -1, D = 1
  for j in [0, 1, 63, 64, 100, DIGIT_NUM_BITS - 1] {
    let point = -table_entry(j);
    let desc = format!("-2^{j} G");
    obs2_run_raw(&mut ctx, &format!("c1_scalar_literal_j{j}"), false, point, &desc, &[(j, minus_one)], &literal, false, "accept", true);
    obs2_run_raw(&mut ctx, &format!("c1_scalar_slots_j{j}"), false, point, &desc, &[(j, minus_one)], &slots_one, false, "accept", true);
  }
  // Not in the brief: the same with the constant term slot 0 as well (the circuit reads x)
  obs2_run_raw(&mut ctx, "c1_scalar_slots_zero_j0", false, -table_entry(0), "-2^0 G", &[(0, minus_one)], &Obs2Divisor::XPlus(DigitFp::ZERO), false, "none (not in the brief)", false);

  // Case 2: Observation 2, amount shape, with the fix. S = -2^j
  for j in [0, 1, 63, 64, 65, 100] {
    let point = -table_entry(j);
    let desc = format!("-2^{j} G (the amount shape's H)");
    let (brief, accept) = if j < AMOUNT_FIX_K { ("accept", true) } else { ("reject", false) };
    obs2_run_raw(&mut ctx, &format!("c2_amount_literal_j{j}"), true, point, &desc, &[(j, minus_one)], &literal, true, brief, accept);
    obs2_run_raw(&mut ctx, &format!("c2_amount_slots_j{j}"), true, point, &desc, &[(j, minus_one)], &slots_one, true, brief, accept);
  }

  // Case 3: control. The honest proof for the scalar (group order) - 2^j, the same point
  // -2^j G, by the library's own decomposition, amount harness, no fix
  for j in [0, 63] {
    obs2_run_library(&mut ctx, &format!("c3_control_j{j}"), true, -two_pow(j), &format!("-2^{j} G = (order - 2^{j}) G"), None, "accept", true);
  }

  // Case 4a: P = the identity (scalar 0)
  eprintln!(
    "OBS2_BUILDER name=c4_identity ScalarDecomposition::new(0)={}",
    if ScalarDecomposition::new(DigitFq::ZERO).is_none() { "None" } else { "Some" }
  );
  // By hand: scalar 0 with the integer digits of the group order (digit sum NUM_BITS), through
  // the library's blind builder
  obs2_run_library(&mut ctx, "c4_identity_by_hand", false, DigitFq::ZERO, "the identity (scalar 0)", Some(digit_vector_for_integer(&order)), "none stated", false);

  // Case 4b: P = +2^j G, by the library's own builder
  for j in [0, 100] {
    obs2_run_library(&mut ctx, &format!("c4_plus_table_j{j}"), false, two_pow(j), &format!("+2^{j} G"), None, "none stated", true);
  }

  // Case 4c: P = -G - 2G = -3G with d_0 = d_1 = -1. The library's builder takes digits as u64
  // (crypto/divisors/src/lib.rs:278, crypto/fcmps/src/tape.rs:115-127), so it cannot be given -1.
  // By hand, with three divisors
  let point = -(G + G.double());
  let two_minus_ones = [(0usize, minus_one), (1usize, minus_one)];
  let three_g_x = Obs2Point::to_xy(-point).unwrap().0;
  let honest_minus_three = ScalarDecomposition::new(-DigitFq::from(3u64))
    .unwrap()
    .scalar_mul_divisor(G)
    .normalize_x_coefficient()
    .unwrap();
  eprintln!(
    "OBS2_BUILDER name=c4_two_minus_one the library's builder takes digits as u64 and cannot hold \
     the field element -1; the three by-hand divisors are: (a) every slot 0 except the constant \
     term 1 (the circuit reads x + 1); (b) x - x(3G), the vertical line through -P = 3G; (c) the \
     library's divisor for the honest decomposition of the scalar -3"
  );
  obs2_run_raw(&mut ctx, "c4_two_minus_one_slots", false, point, "-G - 2G = -3G", &two_minus_ones, &slots_one, false, "reject", false);
  obs2_run_raw(&mut ctx, "c4_two_minus_one_vertical", false, point, "-G - 2G = -3G", &two_minus_ones, &Obs2Divisor::XPlus(-three_g_x), false, "reject", false);
  obs2_run_raw(&mut ctx, "c4_two_minus_one_honest_divisor", false, point, "-G - 2G = -3G", &two_minus_ones, &Obs2Divisor::Library(honest_minus_three), false, "reject", false);

  MEASURE_MODE.store(0, Relaxed);
  EXTRA_ROWS.store(0, Relaxed);

  eprintln!("OBS2_SUMMARY begin");
  for line in &ctx.summary {
    eprintln!("{line}");
  }
  eprintln!("OBS2_SUMMARY end cases={}", ctx.summary.len());
}

// Case 5: table coincidences, computation only. 2^k = +-1 in the scalar field (so modulo the
// group order), for 1 <= k <= 510, and a direct look at the x coordinates of 2^i * generator.
fn obs2_table_check<C: Ciphersuite>(name: &str)
where
  C::G: ec_divisors::DivisorCurve,
{
  use ec_divisors::DivisorCurve;

  let order = digit_modulus::<C::F>();
  let k_max = 2 * 255;
  let mut hits = vec![];
  let mut pow = C::F::ONE;
  for k in 1 ..= k_max {
    pow = pow.double();
    if pow == C::F::ONE {
      hits.push(format!("2^{k}=+1"));
    }
    if pow == -C::F::ONE {
      hits.push(format!("2^{k}=-1"));
    }
  }

  // Direct: the x coordinates of 2^i * generator, i < NUM_BITS. Two entries share an x
  // coordinate exactly when they are equal or negatives of each other
  let num_bits = usize::try_from(C::F::NUM_BITS).unwrap();
  let mut point = C::generator();
  let mut xs = vec![];
  for _ in 0 .. num_bits {
    let (x, _y) = <C::G as DivisorCurve>::to_xy(point).unwrap();
    xs.push(x.to_repr().as_ref().to_vec());
    point = point.double();
  }
  xs.sort();
  xs.dedup();

  eprintln!(
    "TABLE_CHECK curve={name} order=0x{} NUM_BITS={num_bits} k_range=1..={k_max} hits={} [{}] \
     table_entries={num_bits} distinct_x_coordinates={}",
    digit_big_hex(&order),
    hits.len(),
    hits.join(","),
    xs.len(),
  );
}

#[test]
#[ignore]
fn digit_obs2_table_check() {
  obs2_table_check::<Helios>("Helios");
  obs2_table_check::<Selene>("Selene");
  obs2_table_check::<Ed25519>("Ed25519 (not asked for; the group of the tables used in cases 1 to 4)");
}
