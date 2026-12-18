import sys, pathlib
root = pathlib.Path(sys.argv[1])
inc = pathlib.Path(sys.argv[2]).read_text()

def sub(path, old, new, count=1):
    p = root / path
    s = p.read_text()
    assert s.count(old) == count, (path, old[:60], s.count(old))
    p.write_text(s.replace(old, new))

# --- ec-divisors: a constructor for caller-chosen digits
sub('crypto/divisors/src/lib.rs',
'''impl<F: Zeroize + PrimeFieldBits> ScalarDecomposition<F> {
''',
'''impl<F: Zeroize + PrimeFieldBits> ScalarDecomposition<F> {
  /// Lab test hook (fcmp-digit-tests): a decomposition from caller-chosen digits.
  ///
  /// Nothing is checked. `scalar_mul_divisor` then builds the divisor for these digits exactly as
  /// it does for the digits `new` yields.
  #[doc(hidden)]
  pub fn from_parts_unchecked(scalar: F, decomposition: Vec<u64>) -> Self {
    ScalarDecomposition { scalar, decomposition }
  }

''')

# --- fcmps lib.rs: knobs and helpers
sub('crypto/fcmps/src/lib.rs',
'''pub(crate) static DUMMY_GATES: AtomicUsize = AtomicUsize::new(0);
''',
'''pub(crate) static DUMMY_GATES: AtomicUsize = AtomicUsize::new(0);

// fcmp-digit-tests knobs (lab test only). `None` leaves the measurement harness as it was.
#[derive(Clone, Default)]
pub(crate) struct DigitTest {
  // Prover only: the scalar x of the extra opening (little-endian, the leaf curve's scalar field)
  pub(crate) s: [u8; 32],
  // Public: the point X of the extra opening, X + x G = t T (little-endian C1-field coordinates)
  pub(crate) x_pub: ([u8; 32], [u8; 32]),
  // Prover only: digits to commit to in place of the library's decomposition of x
  pub(crate) digits: Option<Vec<u64>>,
  // Prover only: add 1/2 to d_0 and subtract 1/4 from d_1, in the field, after the divisor is made
  pub(crate) fractional: bool,
  // Circuit, both sides: linear constraints d_i = 0 for i >= k
  pub(crate) fix_k: Option<usize>,
  // Circuit, both sides: a linear constraint v = this public constant (little-endian, C1 field)
  pub(crate) v_pub: Option<[u8; 32]>,
}
pub(crate) static DIGIT_TEST: std::sync::Mutex<Option<DigitTest>> = std::sync::Mutex::new(None);

pub(crate) fn digit_test() -> Option<DigitTest> {
  DIGIT_TEST.lock().unwrap_or_else(std::sync::PoisonError::into_inner).clone()
}

// A field element from its canonical little-endian encoding
pub(crate) fn f_from_le<F: PrimeField>(bytes: &[u8; 32]) -> F {
  let mut repr = F::Repr::default();
  repr.as_mut().copy_from_slice(bytes);
  Option::<F>::from(F::from_repr(repr)).expect("DIGIT_TEST: non-canonical field element")
}

// A field element as big-endian hex
pub(crate) fn f_hex<F: PrimeField>(f: &F) -> String {
  let mut res = String::new();
  for byte in f.to_repr().as_ref().iter().rev() {
    res.push_str(&format!("{byte:02x}"));
  }
  res
}
''')

sub('crypto/fcmps/src/lib.rs',
'''  let (s, t) = measure_scalars::<C>();
  <C::OC as Ciphersuite>::G::to_xy((params.T * t) - (params.G * s)).unwrap()
''',
'''  // digit-tests: the test's public point replaces the fixed one, for the prover and the verifier
  if let Some(digit_test) = digit_test() {
    return (f_from_le(&digit_test.x_pub.0), f_from_le(&digit_test.x_pub.1));
  }
  let (s, t) = measure_scalars::<C>();
  <C::OC as Ciphersuite>::G::to_xy((params.T * t) - (params.G * s)).unwrap()
''')

sub('crypto/fcmps/src/lib.rs',
'''    let (s, t) = measure_scalars::<C>();
    let mut extra_claims = None;
    if matches!(mode, 1 | 2) {
      let s_blind = OBlind::new(params.G, ScalarDecomposition::new(s).unwrap()).unwrap();
      let t_blind = OBlind::new(params.T, ScalarDecomposition::new(t).unwrap()).unwrap();
      let s_digits = s_blind.0.scalar.decomposition().to_vec();
''',
'''    let (s, t) = measure_scalars::<C>();
    // digit-tests: the scalar under test replaces the fixed s
    let digit_test = digit_test();
    let s = digit_test
      .as_ref()
      .map(|digit_test| f_from_le::<<C::OC as Ciphersuite>::F>(&digit_test.s))
      .unwrap_or(s);
    let mut extra_claims = None;
    if matches!(mode, 1 | 2) {
      // digit-tests (test 1): caller-chosen digits in place of the library's decomposition. The
      // divisor is still made by the library (`ScalarMulAndDivisor::new` -> `scalar_mul_divisor`)
      let s_decomposition =
        match digit_test.as_ref().and_then(|digit_test| digit_test.digits.clone()) {
          Some(digits) => ScalarDecomposition::from_parts_unchecked(s, digits),
          None => ScalarDecomposition::new(s).unwrap(),
        };
      let s_blind = OBlind::new(params.G, s_decomposition)
        .expect("DIGIT_TEST: OBlind::new returned None for s (the divisor was not usable)");
      let t_blind = OBlind::new(params.T, ScalarDecomposition::new(t).unwrap()).unwrap();
      let mut s_digits = s_blind
        .0
        .scalar
        .decomposition()
        .iter()
        .copied()
        .map(<C::C1 as Ciphersuite>::F::from)
        .collect::<Vec<_>>();
''')

sub('crypto/fcmps/src/lib.rs',
'''      let s_claim = append(&s_blind);
      let t_claim = append(&t_blind);
      extra_claims = Some((s_claim, t_claim, s_digits));
''',
'''      let s_claim = append(&s_blind);
      let t_claim = append(&t_blind);
      // digit-tests (test 2): d_0 + 1/2 and d_1 - 1/4 in the field, written into the committed
      // witness. The divisor stays the honest one
      if digit_test.as_ref().is_some_and(|digit_test| digit_test.fractional) {
        let half = <C::C1 as Ciphersuite>::F::from(2u64).invert().unwrap();
        let quarter = half.square();
        for (i, delta) in [(0usize, half), (1usize, -quarter)] {
          let Variable::CG { commitment, index } = s_claim.dlog[i] else {
            panic!("DIGIT_TEST: a dlog variable is not in a vector commitment")
          };
          c1_tape.commitments[commitment][index] += delta;
          s_digits[i] += delta;
        }
      }
      extra_claims = Some((s_claim, t_claim, s_digits));
''')

sub('crypto/fcmps/src/lib.rs',
'''        Some(s_digits.into_iter().map(<C::C1 as Ciphersuite>::F::from).collect()),
''',
'''        Some(s_digits),
''')

# --- fcmps circuit.rs: v from the committed digits, the fix, the public v
sub('crypto/fcmps/src/circuit.rs',
'''    let (l, r, _o) = self.mul(None, None, witness);
    self.constrain_equal_to_zero(LinComb::from(r).constant(-C::F::ONE));
    self.constrain_equal_to_zero(LinComb::from(l) - &weighted);
''',
'''    // digit-tests: the prover takes v from the committed digits themselves and logs both
    let digit_test = digit_test();
    let witness =
      if digit_test.is_some() { self.eval(&weighted).map(|v| (v, C::F::ONE)) } else { witness };
    if let (Some(_), Some((v, _))) = (&digit_test, witness) {
      let committed = s_dlog
        .iter()
        .map(|d| {
          let hex = f_hex(&self.eval(&LinComb::from(*d)).unwrap());
          let hex = hex.trim_start_matches('0');
          if hex.is_empty() { "0".to_string() } else { hex.to_string() }
        })
        .collect::<Vec<_>>();
      eprintln!("DIGIT_TEST P v=0x{}", f_hex(&v));
      eprintln!("DIGIT_TEST P committed_digits_hex_d0_first=[{}]", committed.join(","));
    }
    let (l, r, _o) = self.mul(None, None, witness);
    self.constrain_equal_to_zero(LinComb::from(r).constant(-C::F::ONE));
    self.constrain_equal_to_zero(LinComb::from(l) - &weighted);

    if let Some(digit_test) = &digit_test {
      // Test 1b, the fix: d_i = 0 for i >= K
      let mut zero_constraints = 0;
      if let Some(k) = digit_test.fix_k {
        for d in s_dlog.iter().skip(k) {
          self.constrain_equal_to_zero(LinComb::from(*d));
          zero_constraints += 1;
        }
      }
      // Harness addition: v = a public constant
      if let Some(v_pub) = &digit_test.v_pub {
        self.constrain_equal_to_zero(LinComb::from(l).constant(-f_from_le::<C::F>(v_pub)));
      }
      eprintln!(
        "DIGIT_TEST {} circuit: fix_k={:?} zero_constraints={} v_pub={}",
        if witness.is_some() { "P" } else { "V" },
        digit_test.fix_k,
        zero_constraints,
        digit_test
          .v_pub
          .as_ref()
          .map(|v_pub| format!("0x{}", f_hex(&f_from_le::<C::F>(v_pub))))
          .unwrap_or("none".to_string()),
      );
    }
''')

p = root / 'crypto/fcmps/src/tests.rs'
p.write_text(p.read_text() + inc)
print("edits applied")
