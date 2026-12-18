# Builds REPORT.md for fcmp-digit-tests-obs2 from the run logs (text processing and integer
# arithmetic only). Usage: python3 -I -B make_obs2_report.py <out dir>
import re, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from check_obs2_logs import parse_cases, parse_table, ORDER, FIELD, N, FIX, T64, MINUS_ONE
out = pathlib.Path(sys.argv[1])
rel, rel_builder = parse_cases(out / 'release-run/cases-stderr.log')
da, da_builder = parse_cases(out / 'debug-assertions-run/cases-stderr.log')
trel = parse_table(out / 'release-run/table_check-stderr.log')
tda = parse_table(out / 'debug-assertions-run/table_check-stderr.log')
assert [c['name'] for c in rel] == [c['name'] for c in da] and len(rel) == 35
kit = (out / 'release-run/inputs.sha256').read_text().strip()
assert kit == (out / 'debug-assertions-run/inputs.sha256').read_text().strip()
rustc = (out / 'rustc-version.txt').read_text().strip()
info = lambda run: (out / run / 'info.txt').read_text()
R = {c['name']: c for c in rel}
D = {c['name']: c for c in da}

def sym(n, minus=False):
    """An exact, readable name for a circuit-field element (checked, not assumed).
    minus: the element is a v - 2^64, so the forms ending in "- 2^64" are tried first."""
    simple = [(0, '0'), (ORDER, 'p'), (ORDER + 1, 'p + 1'), (T64 + 5, '2^64 + 5'), (5, '5'), (FIELD - 3, 'q - 3')]
    compound = [(FIELD - 3 - T64, 'q - 3 - 2^64'), (ORDER - T64, 'p - 2^64'), (ORDER + 1 - T64, 'p + 1 - 2^64')]
    for j in range(N):
        simple += [(FIELD - (1 << j), f'q - 2^{j}'), (ORDER - (1 << j), f'p - 2^{j}'), (1 << j, f'2^{j}')]
        compound += [((FIELD - (1 << j) - T64) % FIELD, f'q - 2^{j} - 2^64'), (ORDER - (1 << j) - T64, f'p - 2^{j} - 2^64')]
    for value, name in (compound + simple if minus else simple + compound):
        if n == value:
            return name
    raise AssertionError(hex(n))

def hx(n):
    return '0x' + format(n, '064x')

def digits_text(c):
    if c['minus_ones'] == c['nonzero']:
        return ', '.join(f'd_{i} = q - 1' for i, _ in c['nz'])
    return f"{c['nonzero']} non-zero, all ordinary integers, largest {max(x for _, x in c['nz'])}, top index {c['nz'][-1][0]} (appendix)"

def built(c):
    if c['built'] == 'yes':
        return 'yes'
    m = re.fullmatch(r'no \(prover returned (.*)\)', c['built'])
    if m:
        return f'no: `{m[1]}`'
    assert c['panics'], c['name']
    loc = c['panics'][0][0].rsplit(':', 1)[0]
    return f'no: panic at `{loc}`'

def verdict(c):
    return c['verify'].split(' ')[0] if c['built'] == 'yes' else 'not run'

def table(names, amount):
    head = '| Test case | Divisor given | Built | Verify | Digits | v |' + (' v - 2^64 |' if amount else '')
    rows = [head, '|---|---|---|---|---|---|' + ('---|' if amount else '')]
    for n in names:
        c = R[n]
        if 'literal' in n: div = 'the constant 1'
        elif n.endswith('slots_zero_j0'): div = 'all words 0 (read as x)'
        elif 'slots' in n: div = 'all words 0, constant term 1 (read as x + 1)'
        elif 'vertical' in n: div = 'x - x(3G)'
        elif 'honest_divisor' in n: div = "library's, for the scalar -3"
        elif n.startswith('sanity'): div = "library's, handed over by hand"
        elif n == 'c4_identity_by_hand': div = "none (the library's builder stopped first)"
        else: div = "library's"
        row = f"| `{n}` | {div} | {built(c)} | {verdict(c)} | {digits_text(c)} | {sym(c['v'])} |"
        if amount:
            row += f" {sym(c['v_minus'], True)} |"
        rows.append(row)
    return '\n'.join(rows)

JS1 = [0, 1, 63, 64, 100, 252]
JS2 = [0, 1, 63, 64, 65, 100]
c1_lit = [f'c1_scalar_literal_j{j}' for j in JS1]; c1_slot = [f'c1_scalar_slots_j{j}' for j in JS1]
c2_lit = [f'c2_amount_literal_j{j}' for j in JS2]; c2_slot = [f'c2_amount_slots_j{j}' for j in JS2]
c4_two = ['c4_two_minus_one_slots', 'c4_two_minus_one_vertical', 'c4_two_minus_one_honest_divisor']
sanity = ['sanity_by_hand_honest_scalar', 'sanity_by_hand_honest_amount']
all_slots = c1_slot + ['c1_scalar_slots_zero_j0'] + c2_slot + c4_two

# Facts the text below states; each is asserted from the logs
TAPE = 'crypto/fcmps/src/tape.rs:178:7'
BLINDS = 'crypto/fcmps/src/prover/blinds.rs:30:35'
for run in (R, D):
    for n in c1_lit + c2_lit:
        assert run[n]['outcome'] == 'NOT BUILT' and [p[0] for p in run[n]['panics']] == [TAPE], n
        assert 'left: FieldElement(Residue { montgomery_form: Uint(0x' + '0' * 64 in run[n]['panics'][0][1], n
    assert run['c4_identity_by_hand']['outcome'] == 'NOT BUILT'
    assert [p[0] for p in run['c4_identity_by_hand']['panics']] == [BLINDS]
    assert 'zero scalar was decomposed' in run['c4_identity_by_hand']['panics'][0][1]
    for n in sanity + ['c3_control_j0', 'c3_control_j63', 'c4_plus_table_j0', 'c4_plus_table_j100']:
        assert run[n]['outcome'] == 'ACCEPTED' and not run[n]['panics'] and run[n]['minus_ones'] == 0, n
    assert sum(len(c['panics']) for c in run.values()) == 13
for n in all_slots:
    assert R[n]['outcome'] == 'REJECTED' and 'verify()=Ok batch_c1=false batch_c2=true' in R[n]['verify'], n
    assert D[n]['built'] == 'no (prover returned Err(AcProveError(InconsistentWitness)))', n
    assert R[n]['prover_logged'] and not R[n]['panics'] and not D[n]['panics'], n
assert not any(c['outcome'] == 'ACCEPTED' and c['minus_ones'] for c in rel + da)
for c in rel:      # deterministic inputs are the same in both runs (the masks and the tree are random)
    assert (c['digits'], c['v'], c['fix']) == (D[c['name']]['digits'], D[c['name']]['v'], D[c['name']]['fix']), c['name']
assert rel_builder[0] == ('c4_identity', 'ScalarDecomposition::new(0)=None') == da_builder[0]
for t in trel + tda:
    assert t['hits'] == 0 and not t['py_hits'] and t['distinct'] == t['entries'] == t['bits'] and t['prime'] and t['kmax'] == 510
assert R['c3_control_j0']['lib']['value'] == ORDER - 1 and R['c3_control_j63']['lib']['value'] == ORDER - 2**63
assert R['c4_plus_table_j0']['lib']['value'] == ORDER + 1 and R['c4_plus_table_j100']['lib']['value'] == 2**100
assert R['c4_identity_by_hand']['lib']['value'] == ORDER
for n in ('c3_control_j0', 'c3_control_j63', 'c4_plus_table_j0', 'c4_plus_table_j100'):
    assert R[n]['lib']['digit_sum'] == N
assert R['sanity_by_hand_honest_scalar']['v'] == ORDER - 1 and R['sanity_by_hand_honest_amount']['v'] == T64 + 5
assert all(R[n]['v'] == FIELD - 3 for n in c4_two)

# The stopped first run: the cases it reached had the same outcome
def first_run(path):
    log = (out / path).read_text(errors='replace').split('OBS2_SUMMARY begin')[0]
    return re.findall(r'DIGIT_RESULT name=(\S+) built=(yes|no) ?.*? verify=(\S+)', log)
fr_rel, fr_da = first_run('aborted-first-run/out-rel1-aborted/cases-stderr.log'), first_run('aborted-first-run/out-da1-aborted/cases-stderr.log')
for rows, run in ((fr_rel, R), (fr_da, D)):
    for name, b, v in rows:
        assert (run[name]['built'] == 'yes') == (b == 'yes') and run[name]['verify'].split(' ')[0] == v.split(' ')[0], name

def seconds(run):
    m = re.search(r'finished in ([0-9.]+)s', (out / run / 'cases-stdout.log').read_text())
    return m[1]

def appendix():
    lines = []
    for n in sanity + ['c3_control_j0', 'c3_control_j63', 'c4_identity_by_hand', 'c4_plus_table_j0', 'c4_plus_table_j100']:
        c = R[n]
        lines.append(f"- `{n}` ({c['nonzero']} non-zero digits, sum {sum(x for _, x in c['nz'])}): " + ' '.join(f'{i}:{x}' for i, x in c['nz']))
    return '\n'.join(lines)

def da_table():
    rows = ['| Test cases | Release build | Debug-assertions build |', '|---|---|---|']
    groups = [('2 harness sanity cases', sanity), ('12 cases with the constant 1 (cases 1 and 2)', c1_lit + c2_lit),
              ('13 one-digit by-hand cases with a divisor the circuit can read (cases 1 and 2: 6 + 1 + 6)', c1_slot + ['c1_scalar_slots_zero_j0'] + c2_slot),
              ('3 two-digit cases (case 4)', c4_two), ('2 controls (case 3)', ['c3_control_j0', 'c3_control_j63']),
              ('identity by hand (case 4)', ['c4_identity_by_hand']), ('P = +2^j G (case 4)', ['c4_plus_table_j0', 'c4_plus_table_j100'])]
    for label, names in groups:
        def cell(run):
            kinds = sorted({(built(run[n]), verdict(run[n])) for n in names})
            assert len(kinds) == 1, (label, kinds)
            b, v = kinds[0]
            return f'built: {b}; verify: {v}'
        rows.append(f'| {label} | {cell(R)} | {cell(D)} |')
    return '\n'.join(rows)

T = {t['name'].split(' ')[0]: t for t in trel}
text = f'''AI DISCLAIMER: All of the text in this file was generated by AI.

# fcmp-digit-tests-obs2: report

CONFIDENTIAL, lab only, for the owner. Nothing here was posted, sent or pushed anywhere. This is
the follow-up to `../../digit-tests/out/REPORT.md` and `../../digit-tests-amount/out/REPORT.md` on
zkSecurity's "Observation 2". Passing tests are evidence, not proof; the wording below is kept to
what was run, and what I only inferred is marked as inferred.

## Notation: the letters are swapped against my two earlier reports

This report uses the brief's letters.

- q = 2^255 - 19 is the circuit field (the scalar field of Selene, where the digits live).
  My two earlier reports called this p.
- p = 2^252 + 27742317777372353535851937790883648493 is the prime order of the Ed25519 group
  (the scalar field of the points whose discrete logarithm is claimed). My two earlier reports
  called this q.
- "-1" as a digit is the circuit-field element q - 1 = `{hx(MINUS_ONE)}`.
- G is the generator the digits are tied to (the harness's `params.G`; the amount shape calls the
  same generator H). B_j = 2^j G is entry j of its table. NUM_BITS = {N}.
- v is the value of the variable that the harness ties to the digits: v = sum 2^i d_i, computed in
  the circuit field.

## Results, one line per case

Release build. Cases 1 and 2 did NOT come out as the brief expected: no proof with a -1 digit was
accepted.

1. Observation 2, scalar shape (j = 0, 1, 63, 64, 100, 252): the divisor D = 1 cannot be given to
   this circuit. Handing the constant 1 to the library panicked at `crypto/fcmps/src/tape.rs:178`
   in all 6 (no proof). The nearest witness that can be committed (d_j = q - 1, all other digits 0,
   every divisor word 0 except the constant term 1) built in all 6 and verify REJECTED all 6.
   v = q - 2^j.
2. Observation 2, amount shape with the fix (j = 0, 1, 63, 64, and 65, 100): the same. The constant
   1 panicked at `tape.rs:178` in all 6; the nearest witness built and was REJECTED in all 6.
   v - 2^64 = q - 2^j - 2^64. The brief expected j = 0..64 accepted and j = 65, 100 rejected; since
   all six were rejected, the two rejections at j = 65 and 100 say nothing about the fix.
3. Control (honest proof for the scalar p - 2^j, j = 0 and 63, library's decomposition, amount
   harness, no fix): both built and ACCEPTED. Ordinary digits, digit sum 253, no q - 1 digit,
   v = p - 2^j.
4. Edge cases. P = identity: the library's builder returns `None` for the scalar 0
   (`crypto/divisors/src/lib.rs:288-290`); by hand through the blind builder it panicked at
   `crypto/fcmps/src/prover/blinds.rs:30` (no proof). P = +2^j G (j = 0, 100): the library's
   builder made both proofs and both were ACCEPTED (they are true statements). Two -1 digits
   (P = -3G, d_0 = d_1 = q - 1): the library's builder cannot take them (digits are `u64`); by
   hand with three different divisors, all 3 built and all 3 were REJECTED, as the brief expected.
5. Table coincidences: 2^k = +1 or -1 never holds modulo the order of Helios or of Selene for
   1 <= k <= 510 (2 * NUM_BITS, NUM_BITS = 255). 0 hits each, in Rust and again in Python.

Two harness sanity cases that are not in the brief (honest digits and divisor, handed over through
the same by-hand path) were ACCEPTED, so the by-hand path itself does not cause the rejections.

In every REJECTED case `Fcmp::verify` returned `Ok` and the C1 batch verifier returned false, as in
the two earlier jobs. Nothing panicked in verify. The 13 panics were all in the prover, inside
`catch_unwind`: 12 at `tape.rs:178` and 1 at `blinds.rs:30`.

## Parameters

- Pin: monero-oxide 676a83a1cdcc574241025cca099c560e2899b498, from the kit tarball.
- Curves: the claimed points are on Ed25519; the circuit is the C1 (Selene) circuit.
- NUM_BITS = {N} (Ed25519 scalar field). Fix in the amount shape: d_i = 0 for i >= {FIX}
  ({N - FIX} constraints), as in fcmp-digit-tests-amount.
- q (circuit field) = `{hx(FIELD)}`
- p (group order) = `{hx(ORDER)}`
- Harness: `MEASURE_MODE=1`, `EXTRA_ROWS=19`, 1 input, 8 layers, as in fcmp-digit-tests-amount.
  The harness asserts X + P = t T in the circuit, with P the point of the digit-tied claim.
  Scalar shape: the fixed t of fcmp-digit-tests. Amount shape: a fresh random mask for every case.

## Setup

- Built and run on machine-b only, in `~/musings-jobs/fcmp-digit-tests-obs2/`, under `nice -n 10` and
  `systemd-run --user --scope -p MemoryMax=6G`, with `cargo test --release --locked --offline`.
  Nothing was built or run on the hub. Nothing was fetched.
- Toolchain: `{rustc}` (`RUSTUP_TOOLCHAIN=1.99.1`).
- Inputs (sha256, the same in both runs):

```
{kit}
```

- The new patch `fcmps-digit-tests-obs2.patch` applies on top of the kit tarball,
  `fcmps-measure-v2.patch`, `fcmps-digit-tests.patch` and `fcmps-digit-tests-amount.patch`, in that
  order. The three older patches are unchanged (the hashes above are the ones in the earlier
  reports). It changes `crypto/fcmps/src/lib.rs` (a by-hand claim in the test knob) and
  `crypto/fcmps/src/tests.rs` (the new tests, a `raw: None` field in the two earlier tests, and
  panic messages printed on one line). It does not touch the gadget, the tape or the divisor
  library.
- Tests, both `#[test] #[ignore]`, run by name: `tests::digit_obs2_table_check` and
  `tests::digit_obs2_cases` ({seconds('release-run')} s in the release build,
  {seconds('debug-assertions-run')} s in the debug-assertions build).
- Two runs: `release-run/` (release profile) and `debug-assertions-run/` (release profile with
  `CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true`).
- A first pair of runs was stopped by me part-way (`kill -TERM` of the two test processes, by PID)
  so that I could add the two harness sanity cases. Its partial logs are in `aborted-first-run/`.
  It had reached {len(fr_rel)} cases (release) and {len(fr_da)} cases (debug-assertions); each had the same outcome as in
  the final runs. Before that, the first build failed on a type error in my test code, which I
  fixed in the patch; no test had run.
- `target` on machine-b was deleted afterwards. The monerod on machine-b was not touched.

## How a claim is set by hand

The brief says to set the digits and the divisor by hand. The patch adds `raw: Option<RawClaim>` to
the test knob. With it set, the prover does not call the library's decomposition or blind builder
for the digit-tied claim. It hands the test's point, a placeholder digit vector and the test's
divisor polynomial to the library's own tape function (`append_claimed_point`, which calls
`append_divisor`, `crypto/fcmps/src/tape.rs:157-198`), and then writes the test's digits, as
circuit-field elements, over the committed digit words. The verifier side is unchanged.

## Why D = 1 could not be built (verified by reading and by the panics)

- The circuit has no variable for the divisor's x coefficient. `Divisor` holds `y`, `yx`,
  `x_from_power_of_2` and `zero` only, and its comment says "The coefficient for x**1 is explicitly
  excluded as it's expected to be normalized to 1" (`crypto/fcmps/ec-gadgets/src/dlog.rs:124-126`,
  `139-140`). The evaluation adds that coefficient as the constant 1 (`dlog.rs:246-249` and
  `297-298`, "Adding x effectively adds a `1 x` term, ensuring the divisor isn't 0").
- So every assignment of the committed divisor words is read by the circuit as a polynomial with
  the term 1 * x. The constant polynomial 1 has no encoding at this pin.
- The library's tape enforces the same on the prover side:
  `assert_eq!(divisor.x_coefficients[0], F::ONE)` at `crypto/fcmps/src/tape.rs:178`. That is the
  assertion that fired in the 12 "literal" cases, with left = 0 (my polynomial's x coefficient)
  and right = 1. The library's own blind builder stops earlier for such a polynomial:
  `normalize_x_coefficient` returns `None` when the x coefficient is 0
  (`crypto/divisors/src/poly/mod.rs:182-185`, called at `crypto/fcmps/src/prover/blinds.rs:31`).
- I did not work around this. I did not change the gadget or remove the assertion. The "slots"
  cases are the nearest thing that can be committed without touching upstream code: the same point
  and digits, and a polynomial whose x coefficient is 1 and whose other coefficients are all 0
  except the constant term 1, so the committed divisor words are (0, ..., 0, 1) and the circuit
  reads x + 1. One more case has the constant term 0 as well (the circuit reads x).

## Case 1: Observation 2, scalar shape

P = -2^j G, so -P is table entry j. d_j = q - 1, every other digit 0. No fix.

{table([n for pair in zip(c1_lit, c1_slot) for n in pair] + ['c1_scalar_slots_zero_j0'], False)}

For the cases that were built, v is from the prover's own log of the committed digits. For the
cases that were not built, it is the value of the digits the test meant to commit.

## Case 2: Observation 2, amount shape, with the fix

S = -2^j, so P = -2^j G (the amount shape's H) and the claim is C_a + 2^64 H = k_a G + S H in the
brief's letters. d_j = q - 1, every other digit 0. Fix: d_i = 0 for i >= 65.

{table([n for pair in zip(c2_lit, c2_slot) for n in pair], True)}

## Case 3: control

The same point -2^j G, proven honestly as the scalar p - 2^j with the library's own decomposition
and divisor. Amount harness, no fix.

{table(['c3_control_j0', 'c3_control_j63'], True)}

Both have digit sum 253, no digit equal to q - 1, and the integer value of the digits is exactly
p - 2^j (checked in Python).

## Case 4: edge cases

{table(['c4_identity_by_hand', 'c4_plus_table_j0', 'c4_plus_table_j100'] + c4_two, False)}

- P = the identity. `ScalarDecomposition::new(0)` returned `None` (logged; the code is
  `crypto/divisors/src/lib.rs:288-290` at the pin). By hand I gave the blind builder the scalar 0
  with the integer digits of p (digit sum 253), through `from_parts_unchecked` from the first job.
  It panicked at `crypto/fcmps/src/prover/blinds.rs:30`, "zero scalar was decomposed": the
  identity has no affine coordinates. No proof was made, so verify did not run. I did not try to
  commit an identity point through the by-hand path, because that path needs affine coordinates
  as well.
- P = +2^j G. The library's builder made both. For j = 0 the scalar is 1, the library added the
  modulus and the digits represent p + 1. For j = 100 the digits represent 2^100 with digit sum
  253 (largest digit 250, top index 93). Both were ACCEPTED. The brief states no expectation for
  these; they are true statements proven honestly.
- Two -1 digits. The brief writes "-P = -3 G"; with P = -G - 2G = -3G the point -P is +3G, which
  is not a table entry. The library's builder takes digits as `u64`
  (`crypto/divisors/src/lib.rs:278`, `crypto/fcmps/src/tape.rs:113-127`), so it cannot hold q - 1;
  these were set by hand. Three divisors were tried: (a) the words (0, ..., 0, 1), read as x + 1;
  (b) x - x(3G), the vertical line through -P; (c) the library's divisor for the honest
  decomposition of the scalar -3. All three were REJECTED. v = q - 3.

## Case 5: table coincidences (computation only)

| Curve | Order | NUM_BITS | k range | 2^k = +1 or -1 | Distinct x of 2^i * generator |
|---|---|---|---|---|---|
| Helios | `{hx(T['Helios']['order'])}` | {T['Helios']['bits']} | 1..510 | never (0 hits) | {T['Helios']['distinct']} of {T['Helios']['entries']} |
| Selene | `{hx(T['Selene']['order'])}` | {T['Selene']['bits']} | 1..510 | never (0 hits) | {T['Selene']['distinct']} of {T['Selene']['entries']} |
| Ed25519 (not asked for) | `{hx(T['Ed25519']['order'])}` | {T['Ed25519']['bits']} | 1..510 | never (0 hits) | {T['Ed25519']['distinct']} of {T['Ed25519']['entries']} |

- The Rust test doubles 1 in each curve's scalar field 510 times and compares with 1 and -1.
  `tools/check_obs2_logs.py` repeats this with Python integers on the orders printed in the log,
  and gets 0 hits as well. Python's Miller-Rabin test (12 bases) reports the three orders as
  probable primes.
- The last column is a direct check on one table per curve, for the ciphersuite's standard
  generator: the x coordinates of 2^i * generator, i < NUM_BITS, are all different, so no two of
  those entries are equal or negatives of each other. It was not run for the harness's random
  generators; for a generator of a prime-order group the 2^k result covers them (inferred from the
  arithmetic, not run).
- Ed25519 is included because the tables in cases 1 to 4 are Ed25519 tables.

## Debug-assertions run

Same patch, same cases. The outcomes differ only where the release build makes a proof from a
witness that does not satisfy the constraints: with debug assertions on, the prover's own check
(`crypto/generalized-bulletproofs/src/arithmetic_circuit_proof.rs:270-336`, compiled only under
`cfg(debug_assertions)`) returns `AcProveError::InconsistentWitness`, so there is no proof.

{da_table()}

The digits and v of every case are the same in both runs (checked). The table check gave the same
three lines.

## Where the library or the harness stopped a case

| What | Where | Reason |
|---|---|---|
| The constant 1 as a divisor (12 cases) | `crypto/fcmps/src/tape.rs:178` | `assert_eq!(divisor.x_coefficients[0], F::ONE)`: the x coefficient was 0 |
| The same, in the circuit | `crypto/fcmps/ec-gadgets/src/dlog.rs:124-126`, `246-249`, `297-298` | no variable for the x coefficient; it is the constant 1 |
| Scalar 0, library's builder | `crypto/divisors/src/lib.rs:288-290` | `ScalarDecomposition::new` returns `None` for 0 |
| Scalar 0, by hand | `crypto/fcmps/src/prover/blinds.rs:30` | `.expect("zero scalar was decomposed")`: the identity has no affine coordinates |
| Digits equal to q - 1 through the library's builder | `crypto/divisors/src/lib.rs:278`, `crypto/fcmps/src/tape.rs:113-127` | digits are `u64`; set by hand instead, as the brief directs |
| Inconsistent witnesses, debug-assertions build only (16 cases) | `crypto/generalized-bulletproofs/src/arithmetic_circuit_proof.rs:270-336` | the prover's witness check returns `InconsistentWitness` |

## Assertions bypassed

None was removed, disabled or changed. On the by-hand path these library steps are not called for
the digit-tied claim, as the brief directs: `ScalarDecomposition::new`, `OBlind::new` (and with it
`normalize_x_coefficient`, `blinds.rs:31`), and the `u64` digit path of `append_dlog` (the tape
gets a placeholder vector of zeros, which passes its length assertion at `tape.rs:124`, and the
digits are then written over the committed words). `tape.rs:178` stayed in force and fired 12
times. The `from_parts_unchecked` hook of the first job is used once, in `c4_identity_by_hand`.

## Why the nearest witnesses are rejected (inferred, not run as such)

This is my reading of the gadget, given as an argument; the tests above are the evidence.

- The gadget's last constraint is lhs = sum w_i d_i + 1 / (intercept + y_P + slope x_P)
  (`dlog.rs:528-556`). The weights are w_i = 1 / (intercept - (y_i - slope x_i)) for table entry i
  (`dlog.rs:466-468`). The last term is the same expression for the point -P.
- When -P is table entry j, the last term equals w_j. With d_j = -1 and every other digit 0 the
  right side is then 0, for every challenge. This is the cancellation Observation 2 describes, and
  it is present at this pin.
- The left side is the divisor's term at the three challenge points. For the constant 1 it would
  be 0. The circuit always reads a polynomial with the term 1 * x, which is not a constant, and
  for such a polynomial the left side is not 0 for all challenges. So the constraint fails except
  with small probability over the challenges. That matches the 13 rejections in cases 1 and 2.
- What stops Observation 2 here is the fixed x coefficient, not a check on the digits. Nothing in
  upstream's circuit constrains a digit to be non-negative or small; `dlog.rs:534-535` says so
  ("not constrained to being a bit ... may be malleated").

## Scope: what was and was not shown

- Shown by running: at this pin, with the library's tape, the witness of Observation 2 (D = 1)
  cannot be committed, and 16 by-hand witnesses with one or two q - 1 digits and a divisor the
  circuit can read were rejected by verify (release) or refused by the prover (debug assertions).
- Not shown: that no accepted witness with a q - 1 digit exists. See open issue 1.
- Only the Ed25519 claim in the C1 circuit was tested. The Helios and Selene discrete-log claims
  (the branch blinds) use the same gadget code but were not given by-hand witnesses.
- Each case was run once per build, with fresh random masks, tree and challenges.
- I did not read the zkSecurity note. I worked from the brief's summary of Observation 2.

## Open issues

1. A -1 digit with a non-constant divisor was not tested. By the argument above (inferred), the
   right side also loses the term of -P when d_j = -1 sits next to other digits that are ordinary
   non-negative integers n_i with sum n_i 2^i = m p (m >= 1) and n_j = 0, and the divisor of those
   table points is an ordinary polynomial with an x coefficient. If that is accepted, its v is
   m p - 2^j: for m = 1 the same v as the control of case 3, for larger m the family the first job
   measured (digits for x plus the group order). With the fix d_i = 0 for i >= 65 it cannot
   exist by the same argument: the n_i are multiplicities of zeros of the divisor, of which there
   are about 254 at most, so sum n_i 2^i over i < 65 stays below 255 * 2^64, far below p. I did
   not build it, because the instruction was not to work around a blocked case.
   The owner can ask for it; it needs `new_divisor` on the table points and no change to upstream.
2. The brief expected cases 1 and 2 to be accepted. They were not, for the reason above. Whether
   the note's Observation 2 assumes a divisor representation without the fixed x coefficient is a
   question for whoever has the note; I could not check it.
3. Case 2's rejections at j = 65 and 100 do not test the fix, because the same witnesses were
   rejected at j = 0..64 too. The fix was tested directly in fcmp-digit-tests-amount.
4. The rejections rest on random challenges. 16 rejections in 16 runs is evidence that these
   witnesses fail, not a proof that the x coefficient rule excludes every constant-like divisor.
5. P = identity could not be reached at all: the harness needs affine coordinates for the claimed
   point, as upstream's tape does. Nothing was learned about how verify treats an identity claim.
6. The P = +2^j G cases were only run honestly. No by-hand witness was tried for them (for example
   the single digit d_j = 1 with the vertical line x - x(B_j)); the brief did not ask for one.

## Appendix: non-zero digits of the library-built cases (release run)

Index:value, values in decimal. These are ordinary integers; as circuit-field elements they are
the same numbers.

{appendix()}

## Files

- `fcmps-digit-tests-obs2.patch`: the new patch. `fcmps-digit-tests.patch` and
  `fcmps-digit-tests-amount.patch`: unchanged copies of the two earlier patches.
- `release-run/`, `debug-assertions-run/`: full logs (`build.log`, `table_check-stderr.log`,
  `cases-stderr.log`, stdout logs, exit codes, `info.txt`, `inputs.sha256`, patch logs,
  `rustc-version.txt`).
- `aborted-first-run/`: partial logs of the stopped first pair of runs.
- `rustc-version.txt`.
- `tools/`: `run.sh` (the runner on machine-b), `apply_edits_obs2.py` and `obs2_tests_append.rs` (how
  the patch was made), `check_obs2_logs.py` (independent arithmetic check) with its two outputs,
  `make_obs2_report.py` (builds this report from the logs and asserts every stated count).
- `SHA256SUMS`: over every file here, written last.
'''
(out / 'REPORT.md').write_text(text)
print('REPORT.md written,', len(text.splitlines()), 'lines')
