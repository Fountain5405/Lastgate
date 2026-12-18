import sys, pathlib
root = pathlib.Path(sys.argv[1])
inc = pathlib.Path(sys.argv[2]).read_text()

def sub(path, old, new, count=1):
    p = root / path
    s = p.read_text()
    assert s.count(old) == count, (path, old[:60], s.count(old))
    p.write_text(s.replace(old, new))

L = 'crypto/fcmps/src/lib.rs'
sub(L, "use ec_divisors::{DivisorCurve, ScalarDecomposition};", "use ec_divisors::{DivisorCurve, Poly, ScalarDecomposition};")

# The knob: a claim set by hand
sub(L, '''  pub(crate) v_pub: Option<[u8; 32]>,
}
''', '''  pub(crate) v_pub: Option<[u8; 32]>,
  // Prover only (digit-tests-obs2): the digit-tied claim set by hand, in place of the library's
  // blind builder
  pub(crate) raw: Option<RawClaim>,
}

// digit-tests-obs2: a claim set by hand. Every value is a little-endian C1-field element.
#[derive(Clone, Default)]
pub(crate) struct RawClaim {
  // The claimed point's affine coordinates
  pub(crate) point: ([u8; 32], [u8; 32]),
  // Every digit, d_0 first
  pub(crate) digits: Vec<[u8; 32]>,
  // The divisor polynomial handed to the library's tape (`append_divisor`), as `Poly`'s fields
  pub(crate) divisor_y: Vec<[u8; 32]>,
  pub(crate) divisor_yx: Vec<Vec<[u8; 32]>>,
  pub(crate) divisor_x: Vec<[u8; 32]>,
  pub(crate) divisor_zero: [u8; 32],
}
''')

p = root / L
s = p.read_text()
start = s.index("      // digit-tests (test 1): caller-chosen digits in place of the library's decomposition. The\n")
end_marker = "      let t_claim = append(&t_blind);\n"
end = s.index(end_marker) + len(end_marker)
old_block = s[start:end]
assert old_block.count("let mut append = |blind") == 1 and old_block.count("OBlind::new(params.T") == 1
new_block = '''      let t_blind = OBlind::new(params.T, ScalarDecomposition::new(t).unwrap()).unwrap();
      let append = |tape: &mut VectorCommitmentTape<<C::C1 as Ciphersuite>::F>,
                    blind: &OBlind<<C::OC as Ciphersuite>::G>| {
        let smd = &blind.0.scalar_mul_and_divisor;
        tape
          .append_claimed_point::<C::OcParameters>(
            Some(blind.0.scalar.decomposition()),
            Some(smd.divisor.clone()),
            Some((smd.x, smd.y)),
            Some(vec![]),
          )
          .0
      };
      let (s_claim, mut s_digits) = if let Some(raw) =
        digit_test.as_ref().and_then(|digit_test| digit_test.raw.clone())
      {
        // digit-tests-obs2: a claim set by hand. The point, every digit (as a field element) and
        // the divisor polynomial come from the test. The divisor still goes through the library's
        // own tape code (`append_claimed_point` -> `append_divisor`), with its asserts
        let f = f_from_le::<<C::C1 as Ciphersuite>::F>;
        let divisor = Poly {
          y_coefficients: raw.divisor_y.iter().map(f).collect(),
          yx_coefficients: raw.divisor_yx.iter().map(|row| row.iter().map(f).collect()).collect(),
          x_coefficients: raw.divisor_x.iter().map(f).collect(),
          zero_coefficient: f(&raw.divisor_zero),
        };
        let placeholder = vec![0u64; raw.digits.len()];
        let claim = c1_tape
          .append_claimed_point::<C::OcParameters>(
            Some(placeholder.as_slice()),
            Some(divisor),
            Some((f(&raw.point.0), f(&raw.point.1))),
            Some(vec![]),
          )
          .0;
        // Write the digits into the committed witness
        let digits = raw.digits.iter().map(f).collect::<Vec<_>>();
        for (i, digit) in digits.iter().enumerate() {
          let Variable::CG { commitment, index } = claim.dlog[i] else {
            panic!("DIGIT_TEST: a dlog variable is not in a vector commitment")
          };
          c1_tape.commitments[commitment][index] = *digit;
        }
        (claim, digits)
      } else {
        // digit-tests (test 1): caller-chosen digits in place of the library's decomposition. The
        // divisor is still made by the library (`ScalarMulAndDivisor::new` -> `scalar_mul_divisor`)
        let s_decomposition =
          match digit_test.as_ref().and_then(|digit_test| digit_test.digits.clone()) {
            Some(digits) => ScalarDecomposition::from_parts_unchecked(s, digits),
            None => ScalarDecomposition::new(s).unwrap(),
          };
        let s_blind = OBlind::new(params.G, s_decomposition)
          .expect("DIGIT_TEST: OBlind::new returned None for s (the divisor was not usable)");
        let s_digits = s_blind
          .0
          .scalar
          .decomposition()
          .iter()
          .copied()
          .map(<C::C1 as Ciphersuite>::F::from)
          .collect::<Vec<_>>();
        (append(&mut c1_tape, &s_blind), s_digits)
      };
      let t_claim = append(&mut c1_tape, &t_blind);
'''
p.write_text(s[:start] + new_block + s[end:])

T = 'crypto/fcmps/src/tests.rs'
sub(T, "DigitTest { s: x_bytes, t: None, x_pub, digits: None, fractional: false, fix_k: None, v_pub: None };",
       "DigitTest { s: x_bytes, t: None, x_pub, digits: None, fractional: false, fix_k: None, v_pub: None, raw: None };")
sub(T, '''    v_pub,
  };
  digit_run_case(ctx, name, expect_accept, &cfg);''', '''    v_pub,
    raw: None,
  };
  digit_run_case(ctx, name, expect_accept, &cfg);''')
# One-line panic messages in the result lines
sub(T, '''  if let Some(s) = payload.downcast_ref::<&str>() {
    (*s).to_string()
  } else if let Some(s) = payload.downcast_ref::<String>() {
    s.clone()
  } else {''', '''  if let Some(s) = payload.downcast_ref::<&str>() {
    (*s).replace('\\n', " | ")
  } else if let Some(s) = payload.downcast_ref::<String>() {
    s.replace('\\n', " | ")
  } else {''')
p = root / T
p.write_text(p.read_text() + inc)
print("edits applied")
