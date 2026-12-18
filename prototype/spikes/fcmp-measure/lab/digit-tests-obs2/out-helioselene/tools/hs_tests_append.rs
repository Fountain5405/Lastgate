
// ---------------------------------------------------------------------------------------------
// fcmp-digit-tests-obs2-hs (lab test only): the obs2 / obs2-mp cases on the first branch-blind
// claim over Helios (first circuit) and over Selene (second circuit). The blind of that claim is
// built here with the scalar -2^j, so the claimed point is P = -2^j h (h the curve's commitment
// generator, the base of the claim's table). The claim is then replaced by a hand-made one through
// the BLIND_TEST knob in lib.rs. Run alone, by name, with --ignored and --test-threads=1.
// ---------------------------------------------------------------------------------------------

const HS_NUM_BITS: usize = 255;
const HS_FIX_K: usize = 65;

fn hs_vector_for_integer(s: &DigitBig) -> Vec<u64> {
  assert_eq!(s[4], 0);
  let mut digits = vec![0u64; HS_NUM_BITS];
  for i in 0 .. 256 {
    if digit_big_bit(s, i) {
      if i < HS_NUM_BITS {
        digits[i] += 1;
      } else {
        digits[HS_NUM_BITS - 1] += 1u64 << (i - (HS_NUM_BITS - 1));
      }
    }
  }
  let target = u64::try_from(HS_NUM_BITS).unwrap();
  let mut sum: u64 = digits.iter().sum();
  assert!(sum <= target, "binary form already has a digit sum above NUM_BITS");
  while sum < target {
    let i = (1 .. HS_NUM_BITS).rev().find(|i| digits[*i] != 0).expect("no weight left to move down");
    digits[i] -= 1;
    digits[i - 1] += 2;
    sum += 1;
  }
  digits
}

// As `mp_digits` of the obs2-mp job, for the integer `value` (= m p) and NUM_BITS = 255
fn hs_mp_digits(value: &DigitBig, j: usize, want_zero: bool) -> Result<Vec<u64>, String> {
  let target = u64::try_from(HS_NUM_BITS).unwrap();
  let mut e = hs_vector_for_integer(value);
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
    let k = ((j + 1) .. HS_NUM_BITS).find(|k| e[*k] != 0).ok_or("no weight above index j")?;
    for i in ((j + 1) ..= k).rev() {
      e[i] -= 1;
      e[i - 1] += 2;
    }
  }
  loop {
    let sum: u64 = e.iter().sum();
    if sum == target {
      break;
    }
    if sum > target {
      let i = (0 .. (HS_NUM_BITS - 1))
        .rev()
        .find(|i| (*i != j) && ((*i + 1) != j) && (e[*i] >= 2))
        .ok_or("no pair of weights left to merge")?;
      e[i] -= 2;
      e[i + 1] += 1;
    } else {
      let i = (1 .. HS_NUM_BITS)
        .rev()
        .find(|i| (*i != j) && ((*i - 1) != j) && (e[*i] >= 1))
        .ok_or("no weight left to move down")?;
      e[i] -= 1;
      e[i - 1] += 2;
    }
  }
  assert!(digit_big_cmp(&digit_value(&e), value) == core::cmp::Ordering::Equal);
  assert_eq!(e.iter().sum::<u64>(), target);
  assert_eq!(e[j] == 0, want_zero);
  Ok(e)
}

fn hs_divisor<G: ec_divisors::DivisorCurve>(h: G, e: &[u64]) -> Result<ec_divisors::Poly<G::FieldElement>, String> {
  let mut points = vec![];
  let mut entry = h;
  for digit in e {
    for _ in 0 .. *digit {
      points.push(entry);
    }
    entry = entry.double();
  }
  let divisor = ec_divisors::new_divisor::<G>(&points)
    .ok_or("ec_divisors::new_divisor returned None (crypto/divisors/src/lib.rs:179-193)")?;
  divisor.normalize_x_coefficient().ok_or_else(|| {
    "normalize_x_coefficient returned None (crypto/divisors/src/poly/mod.rs:182-185)".to_string()
  })
}

#[derive(Clone)]
enum HsDivisor<F: PrimeField + Zeroize> {
  // x coefficient 0, constant term 1: what the library's `line` writes for two identity points
  ConstOneLiteral,
  // every divisor slot 0 except the constant term 1 (the circuit reads x + 1)
  XPlusOne,
  Library(ec_divisors::Poly<F>),
}

fn hs_short_hex<F: PrimeField>(value: &F) -> String {
  let hex = f_hex(value);
  let hex = hex.trim_start_matches('0');
  if hex.is_empty() {
    "0".to_string()
  } else {
    hex.to_string()
  }
}

fn hs_list<F: PrimeField>(values: &[F]) -> Vec<[u8; 32]> {
  values.iter().map(digit_f_le).collect()
}

// Branches with the first blind of one curve set to a chosen scalar, the others random
fn hs_blind_branches(
  params: &FcmpParams<MoneroCurves>,
  branches: Branches<MoneroCurves>,
  output_blinds: Vec<OutputBlinds<<Ed25519 as Ciphersuite>::G>>,
  force: Option<(bool, [u8; 32])>,
) -> BranchesWithBlinds<MoneroCurves> {
  let mut branches_1_blinds = vec![];
  for i in 0 .. branches.necessary_c1_blinds() {
    let scalar = match force {
      Some((false, bytes)) if i == 0 => f_from_le::<<Selene as Ciphersuite>::F>(&bytes),
      _ => <Selene as Ciphersuite>::F::random(&mut OsRng),
    };
    branches_1_blinds.push(
      BranchBlind::<<Selene as Ciphersuite>::G>::new(
        params.curve_1_generators.h(),
        ScalarDecomposition::new(scalar).unwrap(),
      )
      .unwrap(),
    );
  }
  let mut branches_2_blinds = vec![];
  for i in 0 .. branches.necessary_c2_blinds() {
    let scalar = match force {
      Some((true, bytes)) if i == 0 => f_from_le::<<Helios as Ciphersuite>::F>(&bytes),
      _ => <Helios as Ciphersuite>::F::random(&mut OsRng),
    };
    branches_2_blinds.push(
      BranchBlind::<<Helios as Ciphersuite>::G>::new(
        params.curve_2_generators.h(),
        ScalarDecomposition::new(scalar).unwrap(),
      )
      .unwrap(),
    );
  }
  branches.blind(output_blinds, branches_1_blinds, branches_2_blinds).unwrap()
}

// Prove and verify one case. The outcome is the result; nothing here asserts on it.
fn hs_run_case(
  ctx: &mut DigitCtx,
  name: &str,
  force: Option<(bool, [u8; 32])>,
  blind_test: Option<BlindTest>,
  expect_accept: bool,
) {
  use std::panic::{catch_unwind, AssertUnwindSafe};

  eprintln!("HS_CASE_RUN begin name={name}");
  *BLIND_TEST.lock().unwrap() = blind_test;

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
  let blinded = hs_blind_branches(&ctx.params, Branches::new(paths).unwrap(), output_blinds, force);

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
      proof.verify(&mut OsRng, &mut verifier_1, &mut verifier_2, params, ctx.root, ctx.layers, &inputs)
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

  *BLIND_TEST.lock().unwrap() = None;

  let as_expected = accepted.unwrap_or(false) == expect_accept;
  let line = format!(
    "HS_RESULT name={name} built={built_str} verify={verify_str} expected={} as_expected={}",
    if expect_accept { "accept" } else { "reject-or-not-built" },
    if as_expected { "yes" } else { "NO" },
  );
  eprintln!("{line}");
  ctx.summary.push(line);
}

// One hand-made claim on the first blind of curve P (circuit field Q), P_claimed = -2^j h
#[allow(clippy::too_many_arguments)]
fn hs_case<P: Ciphersuite, Q: Ciphersuite>(
  ctx: &mut DigitCtx,
  name: &str,
  helios: bool,
  h: P::G,
  j: usize,
  nonzero_digits: &[(usize, Q::F)],
  divisor: &HsDivisor<Q::F>,
  fix: bool,
  expect_accept: bool,
) where
  P::G: ec_divisors::DivisorCurve<FieldElement = Q::F>,
  P::F: PrimeField + ciphersuite::group::ff::PrimeFieldBits + Zeroize,
{
  let mut table_entry = h;
  let mut scalar = P::F::ONE;
  for _ in 0 .. j {
    table_entry = table_entry.double();
    scalar = scalar.double();
  }
  let point = -table_entry;
  let scalar = -scalar;
  let (x, y) = <P::G as ec_divisors::DivisorCurve>::to_xy(point).unwrap();

  let mut digits = vec![Q::F::ZERO; HS_NUM_BITS];
  for (i, digit) in nonzero_digits {
    digits[*i] = *digit;
  }
  let mut v = Q::F::ZERO;
  let mut pow = Q::F::ONE;
  for digit in &digits {
    v += pow * *digit;
    pow = pow.double();
  }
  let minus_one = -Q::F::ONE;
  let (divisor_desc, divisor_y, divisor_yx, divisor_x, divisor_zero) = match divisor {
    HsDivisor::ConstOneLiteral => (
      "the constant 1 (x coefficient 0, constant term 1), handed to the library's tape",
      vec![Q::F::ZERO],
      vec![],
      vec![Q::F::ZERO],
      Q::F::ONE,
    ),
    HsDivisor::XPlusOne => (
      "every divisor slot 0 except the constant term 1; the circuit reads x + 1",
      vec![],
      vec![],
      vec![Q::F::ONE],
      Q::F::ONE,
    ),
    HsDivisor::Library(poly) => (
      "the library's new_divisor + normalize_x_coefficient for the multiset of e points",
      poly.y_coefficients.to_vec(),
      poly.yx_coefficients.iter().map(|row| row.to_vec()).collect::<Vec<_>>(),
      poly.x_coefficients.to_vec(),
      poly.zero_coefficient,
    ),
  };
  eprintln!(
    "HS_CASE name={name} claim={} j={j} P=\"-2^{j} h\" blind_scalar=0x{} fix={} divisor=\"{divisor_desc}\" \
     nonzero_digit_count={} digits_equal_to_minus_one={} v=0x{}",
    if helios { "helios" } else { "selene" },
    f_hex(&scalar),
    if fix { "d_i=0 for i>=65" } else { "none" },
    digits.iter().filter(|d| **d != Q::F::ZERO).count(),
    digits.iter().filter(|d| **d == minus_one).count(),
    f_hex(&v),
  );
  eprintln!(
    "HS_DIGITS name={name} nonzero_index:hex=[{}]",
    digits
      .iter()
      .enumerate()
      .filter(|(_, d)| **d != Q::F::ZERO)
      .map(|(i, d)| format!("{i}:{}", hs_short_hex(d)))
      .collect::<Vec<_>>()
      .join(",")
  );

  let raw = RawClaim {
    point: (digit_f_le(&x), digit_f_le(&y)),
    digits: hs_list(&digits),
    divisor_y: hs_list(&divisor_y),
    divisor_yx: divisor_yx.iter().map(|row| hs_list(row)).collect(),
    divisor_x: hs_list(&divisor_x),
    divisor_zero: digit_f_le(&divisor_zero),
  };
  let bt = BlindTest { helios, raw, fix_k: if fix { Some(HS_FIX_K) } else { None } };
  hs_run_case(ctx, name, Some((helios, digit_f_le(&scalar))), Some(bt), expect_accept);
}

fn hs_side<P: Ciphersuite, Q: Ciphersuite>(ctx: &mut DigitCtx, helios: bool, h: P::G)
where
  P::G: ec_divisors::DivisorCurve<FieldElement = Q::F>,
  P::F: PrimeField + ciphersuite::group::ff::PrimeFieldBits + Zeroize,
{
  let side = if helios { "helios" } else { "selene" };
  let q_minus_1 = -Q::F::ONE;

  // Case 1: Observation 2, D = 1. d_j = q - 1, every other digit 0
  for j in [0usize, 100] {
    let digits = [(j, q_minus_1)];
    hs_case::<P, Q>(ctx, &format!("hs_{side}_c1_literal_j{j}"), helios, h, j, &digits, &HsDivisor::ConstOneLiteral, false, false);
    hs_case::<P, Q>(ctx, &format!("hs_{side}_c1_slots_j{j}"), helios, h, j, &digits, &HsDivisor::XPlusOne, false, false);
  }

  // Cases 2 and 3: ordinary digits e with value m p (m = 1), j = 100
  let j = 100usize;
  let p = digit_modulus::<P::F>();
  for (kind, want_zero) in [("zero", true), ("pos", false)] {
    let e = match hs_mp_digits(&p, j, want_zero) {
      Ok(e) => e,
      Err(why) => {
        let line = format!("HS_NOT_BUILT side={side} kind={kind} reason=\"no such digit vector: {why}\"");
        eprintln!("{line}");
        ctx.summary.push(line);
        continue;
      }
    };
    let divisor = match hs_divisor::<P::G>(h, &e) {
      Ok(divisor) => divisor,
      Err(why) => {
        let line = format!("HS_NOT_BUILT side={side} kind={kind} reason=\"no divisor: {why}\"");
        eprintln!("{line}");
        ctx.summary.push(line);
        continue;
      }
    };
    eprintln!(
      "HS_E side={side} kind={kind} e_j={} e_digit_sum={} e_max_digit={} e_top_nonzero_index={} \
       e_integer_value=0x{} divisor_y={} divisor_yx={} divisor_x={}",
      e[j],
      e.iter().sum::<u64>(),
      e.iter().max().unwrap(),
      digit_top_index(&e),
      digit_big_hex(&digit_value(&e)),
      divisor.y_coefficients.len(),
      divisor.yx_coefficients.first().map(|row| row.len()).unwrap_or(0),
      divisor.x_coefficients.len(),
    );
    eprintln!(
      "HS_E_DIGITS side={side} kind={kind} nonzero_index:decimal=[{}]",
      e.iter()
        .enumerate()
        .filter(|(_, d)| **d != 0)
        .map(|(i, d)| format!("{i}:{d}"))
        .collect::<Vec<_>>()
        .join(",")
    );
    let mut digits = vec![];
    for (i, digit) in e.iter().enumerate() {
      let digit = if i == j { Q::F::from(*digit) - Q::F::ONE } else { Q::F::from(*digit) };
      if digit != Q::F::ZERO {
        digits.push((i, digit));
      }
    }
    let div = HsDivisor::Library(divisor);
    if want_zero {
      // Case 2: no fix. Case 3: the same witness, d_i = 0 for i >= 65
      hs_case::<P, Q>(ctx, &format!("hs_{side}_c2_mp_m1_j{j}"), helios, h, j, &digits, &div, false, true);
      hs_case::<P, Q>(ctx, &format!("hs_{side}_c3_mp_m1_j{j}_fix"), helios, h, j, &digits, &div, true, false);
    } else {
      // Not in the brief: the same construction with e_j >= 1 (no q - 1 digit): a check that
      // the hand-made path itself verifies
      hs_case::<P, Q>(ctx, &format!("hs_{side}_x_mp_m1_j{j}_pos"), helios, h, j, &digits, &div, false, true);
    }
  }
}

#[test]
#[ignore]
fn digit_obs2_hs_cases() {
  std::panic::set_hook(Box::new(|info| {
    let location = info
      .location()
      .map(|location| format!("{}:{}:{}", location.file(), location.line(), location.column()))
      .unwrap_or("unknown".to_string());
    let message = digit_panic_message(info.payload());
    eprintln!("OBS2_PANIC location={location} message=\"{message}\"");
  }));

  assert_eq!(usize::try_from(<Helios as Ciphersuite>::F::NUM_BITS).unwrap(), HS_NUM_BITS);
  assert_eq!(usize::try_from(<Selene as Ciphersuite>::F::NUM_BITS).unwrap(), HS_NUM_BITS);
  eprintln!("HS_PARAM NUM_BITS={HS_NUM_BITS} fix: d_i=0 for i>={HS_FIX_K}");
  eprintln!(
    "HS_PARAM helios_claim: p(order of Helios)=0x{} q(circuit field = Selene scalar field)=0x{}",
    digit_big_hex(&digit_modulus::<<Helios as Ciphersuite>::F>()),
    digit_big_hex(&digit_modulus::<<Selene as Ciphersuite>::F>())
  );
  eprintln!(
    "HS_PARAM selene_claim: p(order of Selene)=0x{} q(circuit field = Helios scalar field)=0x{}",
    digit_big_hex(&digit_modulus::<<Selene as Ciphersuite>::F>()),
    digit_big_hex(&digit_modulus::<<Helios as Ciphersuite>::F>())
  );

  let layers = 8;
  let (G, T, U, V, params) = random_params(2);
  let (paths, root) = random_paths(&params, layers, 1);
  let blind_scalars = vec![[
    DigitFq::random(&mut OsRng),
    DigitFq::random(&mut OsRng),
    DigitFq::random(&mut OsRng),
    DigitFq::random(&mut OsRng),
  ]];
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

  // Case 4: control, one honest proof, no knob
  hs_run_case(&mut ctx, "hs_control_honest", None, None, true);

  let h_helios = ctx.params.curve_2_generators.h();
  hs_side::<Helios, Selene>(&mut ctx, true, h_helios);
  let h_selene = ctx.params.curve_1_generators.h();
  hs_side::<Selene, Helios>(&mut ctx, false, h_selene);

  eprintln!("HS_SUMMARY begin");
  for line in &ctx.summary {
    eprintln!("{line}");
  }
  eprintln!("HS_SUMMARY end cases={}", ctx.summary.len());
}
