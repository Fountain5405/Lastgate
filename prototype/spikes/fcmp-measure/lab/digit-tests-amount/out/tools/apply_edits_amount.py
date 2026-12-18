import sys, pathlib
root = pathlib.Path(sys.argv[1])
inc = pathlib.Path(sys.argv[2]).read_text()

def sub(path, old, new, count=1):
    p = root / path
    s = p.read_text()
    assert s.count(old) == count, (path, old[:60], s.count(old))
    p.write_text(s.replace(old, new))

# The other scalar of the extra opening (t) becomes settable: the amount shape puts k_a there
sub('crypto/fcmps/src/lib.rs',
'''  pub(crate) s: [u8; 32],
''',
'''  pub(crate) s: [u8; 32],
  // Prover only (digit-tests-amount): the other scalar t of the extra opening, in place of the
  // fixed one (little-endian, the leaf curve's scalar field)
  pub(crate) t: Option<[u8; 32]>,
''')
sub('crypto/fcmps/src/lib.rs',
'''    let mut extra_claims = None;
    if matches!(mode, 1 | 2) {
      // digit-tests (test 1)''',
'''    // digit-tests-amount: the test's t (the mask k_a) replaces the fixed t
    let t = digit_test
      .as_ref()
      .and_then(|digit_test| digit_test.t.as_ref())
      .map(f_from_le::<<C::OC as Ciphersuite>::F>)
      .unwrap_or(t);
    let mut extra_claims = None;
    if matches!(mode, 1 | 2) {
      // digit-tests (test 1)''')
# The previous test keeps the fixed t
sub('crypto/fcmps/src/tests.rs',
'''  let base = DigitTest { s: x_bytes, x_pub, digits: None, fractional: false, fix_k: None, v_pub: None };''',
'''  let base =
    DigitTest { s: x_bytes, t: None, x_pub, digits: None, fractional: false, fix_k: None, v_pub: None };''')
p = root / 'crypto/fcmps/src/tests.rs'
p.write_text(p.read_text() + inc)
print("edits applied")
