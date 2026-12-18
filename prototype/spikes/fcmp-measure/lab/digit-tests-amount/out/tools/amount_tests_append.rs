
// ---------------------------------------------------------------------------------------------
// fcmp-digit-tests-amount (lab test only): the amount shape of the digit-tied opening.
// S = a + 2^64 sits on the digit-tied scalar (s), k_a on the other one (t), and the fix is
// d_i = 0 for i >= 65. The harness asserts X + S G = k T, so X = k T - S G. With H := G, G := T
// and k_a := -k this is -X = C_a + 2^64 H = k_a G + S H, the design's opening with the public
// point negated. Run alone, by name, with --ignored and --test-threads=1.
// ---------------------------------------------------------------------------------------------

const AMOUNT_FIX_K: usize = 65;

fn amount_big_from_u128(value: u128) -> DigitBig {
  [
    u64::try_from(value & u128::from(u64::MAX)).unwrap(),
    u64::try_from(value >> 64).unwrap(),
    0,
    0,
    0,
  ]
}

fn amount_short_hex(big: &DigitBig) -> String {
  let hex = digit_big_hex(big);
  let hex = hex.trim_start_matches('0');
  if hex.is_empty() {
    "0".to_string()
  } else {
    hex.to_string()
  }
}

// a - b as a signed hex integer
fn amount_signed_diff_hex(a: &DigitBig, b: &DigitBig) -> String {
  if digit_big_cmp(a, b) == core::cmp::Ordering::Less {
    format!("-0x{}", amount_short_hex(&digit_big_sub(b, a)))
  } else {
    format!("0x{}", amount_short_hex(&digit_big_sub(a, b)))
  }
}

// Digits for the INTEGER `s` with no weight above index `top` and digit sum NUM_BITS: the binary
// form of s, bits above `top` folded onto `top`, then weight moved down from the highest non-zero
// digit. `None` if no such vector exists (s too large for the digit sum, or s < NUM_BITS).
fn amount_digits_capped(s: &DigitBig, top: usize) -> Option<Vec<u64>> {
  assert_eq!(s[4], 0);
  assert!(top < DIGIT_NUM_BITS);
  let mut digits = vec![0u64; DIGIT_NUM_BITS];
  for i in 0 .. 256 {
    if digit_big_bit(s, i) {
      if i <= top {
        digits[i] += 1;
      } else {
        // 2^16 already exceeds any allowed digit sum
        if (i - top) >= 16 {
          None?;
        }
        digits[top] += 1u64 << (i - top);
      }
    }
  }
  let target = u64::try_from(DIGIT_NUM_BITS).unwrap();
  let mut sum: u64 = digits.iter().sum();
  if sum > target {
    None?;
  }
  while sum < target {
    let i = (1 ..= top).rev().find(|i| digits[*i] != 0)?;
    digits[i] -= 1;
    digits[i - 1] += 2;
    sum += 1;
  }
  Some(digits)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AmountDigits {
  // The library's own decomposition of S
  Library,
  // Caller-chosen digits for the integer S + q (as test 1 of fcmp-digit-tests)
  PlusQ,
  // The library's decomposition if it has no weight at or above index 65, else caller-chosen
  // digits for the integer S with no weight above index 64, if any exist
  WithinFix,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AmountPin {
  None,
  // A public constraint v = the value of the digits this case commits to
  IntendedV,
  // A public constraint v = that value plus one
  IntendedVPlusOne,
}

// One proof of the amount shape. `a` is the amount, S = a + 2^64.
fn amount_run_case(
  ctx: &mut DigitCtx,
  name: &str,
  a: i128,
  digits_kind: AmountDigits,
  fix: bool,
  pin: AmountPin,
  expect_accept: bool,
) {
  use core::cmp::Ordering;

  let q = digit_modulus::<DigitFq>();
  let two_64 = amount_big_from_u128(1u128 << 64);

  let s_u128 = u128::try_from(a + (1i128 << 64)).expect("S = a + 2^64 must not be negative");
  let s_int = amount_big_from_u128(s_u128);
  let s_bytes = digit_big_to_le32(&s_int);
  let s_fq = f_from_le::<DigitFq>(&s_bytes);

  // The library's own decomposition of S, whatever this case then commits to
  let library = ScalarDecomposition::new(s_fq).unwrap().decomposition().to_vec();
  let library_value = digit_value(&library);
  let library_added_modulus = if digit_big_cmp(&library_value, &s_int) == Ordering::Equal {
    "no"
  } else if digit_big_cmp(&library_value, &digit_big_add(&s_int, &q)) == Ordering::Equal {
    "yes"
  } else {
    "UNEXPECTED-VALUE"
  };

  let (digits_source, chosen): (String, Option<Vec<u64>>) = match digits_kind {
    AmountDigits::Library => ("library".to_string(), None),
    AmountDigits::PlusQ => (
      "caller-chosen for the integer S+q".to_string(),
      Some(digit_vector_for_integer(&digit_big_add(&s_int, &q))),
    ),
    AmountDigits::WithinFix => {
      if digit_top_index(&library) < AMOUNT_FIX_K {
        ("library (it has no weight at or above index 65)".to_string(), None)
      } else if let Some(digits) = amount_digits_capped(&s_int, AMOUNT_FIX_K - 1) {
        ("caller-chosen for the integer S, no weight above index 64".to_string(), Some(digits))
      } else {
        (
          "library (NO digit vector for S with digit sum NUM_BITS has all weight below index 65)"
            .to_string(),
          None,
        )
      }
    }
  };
  let digits = chosen.clone().unwrap_or(library.clone());
  assert_eq!(digits.len(), DIGIT_NUM_BITS);

  let v_int = digit_value(&digits);
  let v_fp = digit_value_in_field::<DigitFp>(&digits);
  let two_64_fp = f_from_le::<DigitFp>(&digit_big_to_le32(&two_64));

  // The other scalar (the commitment mask), fresh per case, and the public point
  let k = DigitFq::random(&mut OsRng);
  let X = <Ed25519 as Ciphersuite>::G::to_xy((ctx.T * k) - (ctx.G * s_fq)).unwrap();

  let v_pub = match pin {
    AmountPin::None => None,
    AmountPin::IntendedV => Some(digit_f_le(&v_fp)),
    AmountPin::IntendedVPlusOne => Some(digit_f_le(&(v_fp + DigitFp::ONE))),
  };

  eprintln!(
    "AMOUNT_CASE name={name} a={a} S=a+2^64=0x{} digits_source=\"{digits_source}\" \
     library_added_modulus={library_added_modulus} library_top_index={} fix={} pin={} \
     digit_sum={} top_nonzero_index={} v_integer=0x{} v_minus_2^64_integer={} \
     v_minus_2^64_mod_p=0x{}",
    amount_short_hex(&s_int),
    digit_top_index(&library),
    if fix { "d_i=0 for i>=65" } else { "none" },
    match pin {
      AmountPin::None => "none",
      AmountPin::IntendedV => "v_pub=v",
      AmountPin::IntendedVPlusOne => "v_pub=v+1",
    },
    digits.iter().sum::<u64>(),
    digit_top_index(&digits),
    amount_short_hex(&v_int),
    amount_signed_diff_hex(&v_int, &two_64),
    f_hex(&(v_fp - two_64_fp)),
  );
  eprintln!("AMOUNT_DIGITS name={name} hex_d0_first=[{}]", digit_vector_hex(&digits));

  let cfg = DigitTest {
    s: s_bytes,
    t: Some(digit_f_le(&k)),
    x_pub: (digit_f_le(&X.0), digit_f_le(&X.1)),
    digits: chosen,
    fractional: false,
    fix_k: if fix { Some(AMOUNT_FIX_K) } else { None },
    v_pub,
  };
  digit_run_case(ctx, name, expect_accept, &cfg);
}

#[test]
#[ignore]
fn digit_amount_cases() {
  use core::{cmp::Ordering, sync::atomic::Ordering::Relaxed};

  assert_eq!(usize::try_from(DigitFq::NUM_BITS).unwrap(), DIGIT_NUM_BITS);
  let q = digit_modulus::<DigitFq>();
  let p = digit_modulus::<DigitFp>();
  let num_bits_u64 = u64::try_from(DIGIT_NUM_BITS).unwrap();
  eprintln!("AMOUNT_PARAM NUM_BITS={DIGIT_NUM_BITS} fix: d_i=0 for i>={AMOUNT_FIX_K}");
  eprintln!("AMOUNT_PARAM q=0x{}", digit_big_hex(&q));
  eprintln!("AMOUNT_PARAM p=0x{}", digit_big_hex(&p));
  // With the fix and digit sum NUM_BITS, the integer S is at most NUM_BITS * 2^64, below q
  let cap = digit_big_shifted(num_bits_u64, AMOUNT_FIX_K - 1);
  assert_eq!(digit_big_cmp(&cap, &q), Ordering::Less);
  eprintln!("AMOUNT_PARAM NUM_BITS*2^64=0x{} < q", amount_short_hex(&cap));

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

  let two_64: i128 = 1i128 << 64;
  let a_max = two_64 - 1;
  use AmountDigits::{Library, PlusQ, WithinFix};

  // Case 1: honest amounts, with the fix
  let mut honest = vec![("a_0".to_string(), 0i128), ("a_1".to_string(), 1), ("a_max".to_string(), a_max)];
  for i in 1 ..= 5 {
    honest.push((format!("a_rand{i}"), i128::from(OsRng.next_u64())));
  }
  for (label, a) in &honest {
    amount_run_case(&mut ctx, &format!("c1_honest_fix_{label}"), *a, Library, true, AmountPin::None, true);
  }
  // Harness sanity: the public-v constraint is live in this build
  amount_run_case(&mut ctx, "sanity_honest_fix_vpub_wrong_a_1", 1, Library, true, AmountPin::IntendedVPlusOne, false);

  // Case 3: digits for S + q, with the fix
  let three = [("a_0", 0i128), ("a_1", 1), ("a_max", a_max)];
  for (label, a) in three {
    amount_run_case(&mut ctx, &format!("c3_plus_q_fix_{label}"), a, PlusQ, true, AmountPin::None, false);
  }

  // Case 4: the same, without the fix (and again with v pinned publicly to (S + q) mod p)
  for (label, a) in three {
    amount_run_case(&mut ctx, &format!("c4_plus_q_nofix_{label}"), a, PlusQ, false, AmountPin::None, true);
  }
  for (label, a) in three {
    amount_run_case(&mut ctx, &format!("c4_plus_q_nofix_vpub_{label}"), a, PlusQ, false, AmountPin::IntendedV, true);
  }

  // Case 5: what the circuit allows on its own, with the fix, no range proof
  let five = [
    ("a_2p64", two_64),
    ("a_2p64_plus_1000", two_64 + 1000),
    ("a_200x2p64", 200 * two_64),
    ("a_minus_1", -1i128),
  ];
  for (label, a) in five {
    amount_run_case(&mut ctx, &format!("c5_fix_{label}"), a, WithinFix, true, AmountPin::None, true);
  }
  for (label, a) in five {
    amount_run_case(&mut ctx, &format!("c5_fix_vpub_{label}"), a, WithinFix, true, AmountPin::IntendedV, true);
  }

  // Extras (not in the brief): the edges of what the fix allows, S in [NUM_BITS, NUM_BITS * 2^64]
  amount_run_case(&mut ctx, "x_fix_S_253x2p64", 252 * two_64, WithinFix, true, AmountPin::None, true);
  amount_run_case(&mut ctx, "x_fix_S_254x2p64", 253 * two_64, WithinFix, true, AmountPin::None, false);
  amount_run_case(&mut ctx, "x_fix_S_253", 253 - two_64, WithinFix, true, AmountPin::None, true);
  amount_run_case(&mut ctx, "x_fix_S_252", 252 - two_64, WithinFix, true, AmountPin::None, false);

  MEASURE_MODE.store(0, Relaxed);
  EXTRA_ROWS.store(0, Relaxed);

  eprintln!("AMOUNT_SUMMARY begin");
  for line in &ctx.summary {
    eprintln!("{line}");
  }
  eprintln!("AMOUNT_SUMMARY end cases={}", ctx.summary.len());
}

// Case 2: the library's decomposition and divisor for many S in [2^64, 2^65). No proofs.
#[test]
#[ignore]
fn digit_amount_sweep() {
  use core::cmp::Ordering;
  use std::panic::{catch_unwind, AssertUnwindSafe};

  let count = std::env::var("DIGIT_AMOUNT_SWEEP_N").ok().map(|n| n.parse::<usize>().unwrap()).unwrap_or(10_000);
  let threads = std::env::var("DIGIT_AMOUNT_THREADS").ok().map(|n| n.parse::<usize>().unwrap()).unwrap_or(12);

  let q = digit_modulus::<DigitFq>();
  let generator = <Ed25519 as Ciphersuite>::G::random(&mut OsRng);
  let mut generator_hex = String::new();
  for byte in generator.to_bytes() {
    generator_hex.push_str(&format!("{byte:02x}"));
  }
  eprintln!(
    "SWEEP_PARAM random_S={count} plus both ends (2^64 and 2^65-1) threads={threads} \
     NUM_BITS={DIGIT_NUM_BITS} generator(compressed Ed25519, random)={generator_hex}"
  );

  // S = 2^64 + offset
  let mut offsets = vec![0u64, u64::MAX];
  for _ in 0 .. count {
    offsets.push(OsRng.next_u64());
  }

  // (digit sum, top index, value kind, divisor)
  type Row = (u64, usize, &'static str, String);
  let check = |offset: u64| -> Row {
    let s_int: DigitBig = [offset, 1, 0, 0, 0];
    let s_fq = f_from_le::<DigitFq>(&digit_big_to_le32(&s_int));
    let decomposition = ScalarDecomposition::new(s_fq).unwrap();
    let digits = decomposition.decomposition().to_vec();
    let value = digit_value(&digits);
    let value_kind = if digit_big_cmp(&value, &s_int) == Ordering::Equal {
      "S"
    } else if digit_big_cmp(&value, &digit_big_add(&s_int, &q)) == Ordering::Equal {
      "S+q"
    } else {
      "other"
    };
    let divisor = match catch_unwind(AssertUnwindSafe(|| {
      decomposition.scalar_mul_divisor(generator).normalize_x_coefficient().is_some()
    })) {
      Ok(true) => "usable".to_string(),
      Ok(false) => "NOT-USABLE".to_string(),
      Err(payload) => format!("PANICKED({})", digit_panic_message(payload.as_ref())),
    };
    (digits.iter().sum::<u64>(), digit_top_index(&digits), value_kind, divisor)
  };

  let chunk_len = offsets.len().div_ceil(threads.max(1));
  let mut rows: Vec<Row> = Vec::with_capacity(offsets.len());
  std::thread::scope(|scope| {
    let handles = offsets
      .chunks(chunk_len)
      .map(|chunk| scope.spawn(|| chunk.iter().map(|offset| check(*offset)).collect::<Vec<_>>()))
      .collect::<Vec<_>>();
    for handle in handles {
      rows.extend(handle.join().unwrap());
    }
  });
  assert_eq!(rows.len(), offsets.len());

  let num_bits_u64 = u64::try_from(DIGIT_NUM_BITS).unwrap();
  let (mut bad_sum, mut high_weight, mut added_modulus, mut other_value, mut unusable, mut panicked) =
    (0, 0, 0, 0, 0, 0);
  let mut top_histogram = std::collections::BTreeMap::<usize, usize>::new();
  for (i, (offset, (sum, top, value_kind, divisor))) in offsets.iter().zip(&rows).enumerate() {
    let anomalous = (*sum != num_bits_u64) ||
      (*top >= AMOUNT_FIX_K) ||
      (*value_kind != "S") ||
      (divisor != "usable");
    eprintln!(
      "SWEEP i={i} S=0x1{offset:016x} digit_sum={sum} top_nonzero_index={top} \
       integer_value={value_kind} divisor={divisor}{}",
      if anomalous { " ANOMALY" } else { "" }
    );
    bad_sum += usize::from(*sum != num_bits_u64);
    high_weight += usize::from(*top >= AMOUNT_FIX_K);
    added_modulus += usize::from(*value_kind == "S+q");
    other_value += usize::from(*value_kind == "other");
    unusable += usize::from(divisor == "NOT-USABLE");
    panicked += usize::from(divisor.starts_with("PANICKED"));
    *top_histogram.entry(*top).or_insert(0) += 1;
  }
  eprintln!(
    "SWEEP_SUMMARY total={} digit_sum_not_NUM_BITS={bad_sum} weight_at_or_above_65={high_weight} \
     library_added_modulus={added_modulus} integer_value_neither_S_nor_S_plus_q={other_value} \
     no_usable_divisor={unusable} divisor_panicked={panicked} top_index_histogram={top_histogram:?}",
    rows.len()
  );
}
