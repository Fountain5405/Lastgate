
// ---------------------------------------------------------------------------------------------
// fcmp-digit-tests-obs2-mp (lab test only): a -1 digit next to ordinary digits that represent
// m * p (p the group order). P = -2^j G, e = ordinary digits with value m p, d = e except
// d_j = e_j - 1 in the circuit field, divisor = the library's `new_divisor` for the multiset of
// e points. Run alone, by name, with --ignored and --test-threads=1.
// ---------------------------------------------------------------------------------------------

// m * (the group order) as an integer
fn mp_multiple(m: u64) -> DigitBig {
  let order = digit_modulus::<DigitFq>();
  let mut res = [0u64; 5];
  for _ in 0 .. m {
    res = digit_big_add(&res, &order);
  }
  res
}

// Ordinary non-negative digits e with integer value m p and digit sum NUM_BITS, where e_j is 0
// (`want_zero`) or at least 1. It starts from `digit_vector_for_integer` (the binary form, with
// the top weight moved down until the digit sum is NUM_BITS) and moves weight between
// neighbouring indices, which keeps the value: (e_i - 1, e_(i-1) + 2) or (e_i - 2, e_(i+1) + 1)
fn mp_digits(m: u64, j: usize, want_zero: bool) -> Result<Vec<u64>, String> {
  let target = u64::try_from(DIGIT_NUM_BITS).unwrap();
  let value = mp_multiple(m);
  let mut e = digit_vector_for_integer(&value);
  if want_zero {
    while e[j] >= 2 {
      e[j] -= 2;
      e[j + 1] += 1;
    }
    if e[j] == 1 {
      if j == 0 {
        return Err("m p is odd, so e_0 is odd in every digit vector with value m p".to_string());
      }
      e[j] -= 1;
      e[j - 1] += 2;
    }
  } else if e[j] == 0 {
    let k = ((j + 1) .. DIGIT_NUM_BITS).find(|k| e[*k] != 0).ok_or("no weight above index j")?;
    for i in ((j + 1) ..= k).rev() {
      e[i] -= 1;
      e[i - 1] += 2;
    }
  }
  // Bring the digit sum back to NUM_BITS without touching index j
  loop {
    let sum: u64 = e.iter().sum();
    if sum == target {
      break;
    }
    if sum > target {
      let i = (0 .. (DIGIT_NUM_BITS - 1))
        .rev()
        .find(|i| (*i != j) && ((*i + 1) != j) && (e[*i] >= 2))
        .ok_or("no pair of weights left to merge")?;
      e[i] -= 2;
      e[i + 1] += 1;
    } else {
      let i = (1 .. DIGIT_NUM_BITS)
        .rev()
        .find(|i| (*i != j) && ((*i - 1) != j) && (e[*i] >= 1))
        .ok_or("no weight left to move down")?;
      e[i] -= 1;
      e[i - 1] += 2;
    }
  }
  assert!(digit_big_cmp(&digit_value(&e), &value) == core::cmp::Ordering::Equal);
  assert_eq!(e.iter().sum::<u64>(), target);
  assert_eq!(e[j] == 0, want_zero);
  Ok(e)
}

// The divisor for the multiset of e points (e_i copies of 2^i G), by the library's `new_divisor`
fn mp_divisor(G: Obs2Point, e: &[u64]) -> Result<ec_divisors::Poly<DigitFp>, String> {
  let mut points = vec![];
  let mut entry = G;
  for digit in e {
    for _ in 0 .. *digit {
      points.push(entry);
    }
    entry = entry.double();
  }
  let divisor = ec_divisors::new_divisor::<Obs2Point>(&points)
    .ok_or("ec_divisors::new_divisor returned None (crypto/divisors/src/lib.rs:179-193)")?;
  divisor.normalize_x_coefficient().ok_or_else(|| {
    "normalize_x_coefficient returned None (crypto/divisors/src/poly/mod.rs:182-185)".to_string()
  })
}

#[allow(clippy::too_many_arguments)]
fn mp_run_case(
  ctx: &mut DigitCtx,
  name: &str,
  amount_shape: bool,
  m: u64,
  j: usize,
  want_zero: bool,
  fix: bool,
  // Negative control only: leave d_j = e_j, without the - 1
  keep_digit: bool,
  brief_expects: &str,
  expect_accept: bool,
) {
  use std::panic::{catch_unwind, AssertUnwindSafe};

  let shape = if amount_shape { "amount" } else { "scalar" };
  let fix_text = if fix { "d_i=0 for i>=65" } else { "none" };
  let mut not_built = |ctx: &mut DigitCtx, why: &str| {
    let line = format!(
      "MP_NOT_BUILT name={name} shape={shape} m={m} j={j} want_e_j={} fix={fix_text} \
       brief_expects=\"{brief_expects}\" reason=\"{why}\"",
      if want_zero { "0" } else { ">=1" },
    );
    eprintln!("{line}");
    ctx.summary.push(line);
  };

  let e = match mp_digits(m, j, want_zero) {
    Ok(e) => e,
    Err(why) => {
      not_built(ctx, &format!("no such digit vector: {why}"));
      return;
    }
  };
  let G = ctx.G;
  let divisor = match catch_unwind(AssertUnwindSafe(|| mp_divisor(G, &e))) {
    Ok(Ok(divisor)) => divisor,
    Ok(Err(why)) => {
      not_built(ctx, &format!("no divisor: {why}"));
      return;
    }
    Err(payload) => {
      not_built(ctx, &format!("the divisor code panicked: {}", digit_panic_message(&*payload)));
      return;
    }
  };

  let d_j = if keep_digit { DigitFp::from(e[j]) } else { DigitFp::from(e[j]) - DigitFp::ONE };
  let mut digits = vec![];
  for (i, digit) in e.iter().enumerate() {
    let digit = if i == j { d_j } else { DigitFp::from(*digit) };
    if digit != DigitFp::ZERO {
      digits.push((i, digit));
    }
  }
  eprintln!(
    "MP_CASE name={name} shape={shape} m={m} j={j} want_e_j={} e_j={} d_j=0x{} keep_digit={keep_digit} \
     e_digit_sum={} e_max_digit={} e_top_nonzero_index={} e_integer_value=0x{} divisor_points={} \
     divisor_y_coefficients={} divisor_yx_coefficients={} divisor_x_coefficients={}",
    if want_zero { "0" } else { ">=1" },
    e[j],
    obs2_short_hex(&d_j),
    e.iter().sum::<u64>(),
    e.iter().max().unwrap(),
    digit_top_index(&e),
    digit_big_hex(&digit_value(&e)),
    e.iter().sum::<u64>(),
    divisor.y_coefficients.len(),
    divisor.yx_coefficients.first().map(|row| row.len()).unwrap_or(0),
    divisor.x_coefficients.len(),
  );
  eprintln!(
    "MP_E name={name} nonzero_index:decimal=[{}]",
    e.iter()
      .enumerate()
      .filter(|(_, digit)| **digit != 0)
      .map(|(i, digit)| format!("{i}:{digit}"))
      .collect::<Vec<_>>()
      .join(",")
  );

  let mut point = G;
  for _ in 0 .. j {
    point = point.double();
  }
  obs2_run_raw(
    ctx,
    name,
    amount_shape,
    -point,
    &format!("-2^{j} G"),
    &digits,
    &Obs2Divisor::Library(divisor),
    fix,
    brief_expects,
    expect_accept,
  );
}

#[test]
#[ignore]
fn digit_obs2_mp_cases() {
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
  eprintln!("MP_PARAM NUM_BITS={DIGIT_NUM_BITS} fix (amount shape): d_i=0 for i>={AMOUNT_FIX_K}");
  eprintln!(
    "MP_PARAM q=0x{} (the circuit field)",
    digit_big_hex(&digit_modulus::<DigitFp>())
  );
  eprintln!("MP_PARAM p=0x{} (the group order)", digit_big_hex(&digit_modulus::<DigitFq>()));
  eprintln!("MP_PARAM minus_one=0x{} (the circuit-field element -1)", f_hex(&-DigitFp::ONE));
  for m in [1u64, 2] {
    let value = mp_multiple(m);
    eprintln!(
      "MP_PARAM m={m} m_p=0x{} ScalarDecomposition::new(m p mod p)={} \
       test_helper_digits_all_below_index_65={}",
      digit_big_hex(&value),
      if ScalarDecomposition::new(DigitFq::ZERO).is_none() { "None" } else { "Some" },
      if amount_digits_capped(&value, AMOUNT_FIX_K - 1).is_none() { "None" } else { "Some" },
    );
  }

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

  let kind = |want_zero: bool| if want_zero { "zero" } else { "pos" };

  // Case 3 first (two short cross-checks): scalar shape, no fix
  mp_run_case(&mut ctx, "mp3_scalar_m2_j0_zero", false, 2, 0, true, false, false, "accept", true);
  mp_run_case(&mut ctx, "mp3_scalar_m1_j100_zero", false, 1, 100, true, false, false, "accept", true);

  // Case 1: amount shape, no fix
  for m in [1u64, 2] {
    for j in [0usize, 64, 100] {
      for want_zero in [true, false] {
        let name = format!("mp1_amount_m{m}_j{j}_{}", kind(want_zero));
        mp_run_case(&mut ctx, &name, true, m, j, want_zero, false, false, "accept", true);
      }
    }
  }

  // Not in the brief: a negative control. The same witness as mp1_amount_m1_j64_zero, except
  // that d_64 stays e_64 = 0 instead of -1
  mp_run_case(&mut ctx, "mpx_amount_m1_j64_zero_digit_kept", true, 1, 64, true, false, true, "none (not in the brief)", false);

  // Case 2: the same witnesses, amount shape, with the fix
  for m in [1u64, 2] {
    for j in [0usize, 64, 100] {
      for want_zero in [true, false] {
        let name = format!("mp2_amount_fix_m{m}_j{j}_{}", kind(want_zero));
        mp_run_case(&mut ctx, &name, true, m, j, want_zero, true, false, "impossible or reject", false);
      }
    }
  }

  MEASURE_MODE.store(0, Relaxed);
  EXTRA_ROWS.store(0, Relaxed);

  eprintln!("OBS2_SUMMARY begin");
  for line in &ctx.summary {
    eprintln!("{line}");
  }
  eprintln!("OBS2_SUMMARY end cases={}", ctx.summary.len());
}
