# Builds REPORT.md for fcmp-digit-tests-amount from the run logs (text processing and integer
# arithmetic only). Usage: python3 -I make_amount_report.py <out dir>
import re, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from check_amount_logs import parse_cases, parse_sweep, q, p, N, FIX, T64
out = pathlib.Path(sys.argv[1])
rel = parse_cases(out / 'release-run/cases-stderr.log')
da = parse_cases(out / 'debug-assertions-run/cases-stderr.log')
srel = parse_sweep(out / 'release-run/sweep-stderr.log')
sda = parse_sweep(out / 'debug-assertions-run/sweep-stderr.log')
assert [c['name'] for c in rel] == [c['name'] for c in da]
kit = (out / 'release-run/inputs.sha256').read_text().strip()
assert kit == (out / 'debug-assertions-run/inputs.sha256').read_text().strip()
rustc = (out / 'rustc-version.txt').read_text().strip()
info = lambda run: (out / run / 'info.txt').read_text()

def integer(n):
    """A readable exact integer."""
    known = {0: '0', 1: '1', -1: '-1', T64 - 1: '2^64 - 1', T64: '2^64', T64 + 1000: '2^64 + 1000',
             200 * T64: '200 * 2^64', 252 * T64: '252 * 2^64', 253 * T64: '253 * 2^64', 254 * T64: '254 * 2^64', 252: '252', 253: '253',
             253 - T64: '253 - 2^64', 252 - T64: '252 - 2^64'}
    if n in known:
        return known[n]
    for a, name in ((0, 'q'), (1, 'q + 1'), (T64 - 1, 'q + 2^64 - 1'), (252 - T64, 'q + 252 - 2^64')):
        if n == a + q:
            return name
    return str(n) if abs(n) < 2**70 else hex(n)

def verdict(c):
    return c['verify'].split(' ')[0] if c['built'] == 'yes' else 'not run'

def built(c):
    if c['built'] == 'yes':
        return 'yes'
    m = re.fullmatch(r'no \(prover returned (.*)\)', c['built'])
    return f"no: `{m[1]}`" if m else c['built']

def table(cases, prefix, show_a=True):
    rows = ['| Test case | a | Built | Verify | v - 2^64 (integer) | Top index |', '|---|---|---|---|---|---|']
    for c in cases:
        if c['name'].startswith(prefix):
            rows.append(f"| `{c['name']}` | {integer(c['a'])} | {built(c)} | {verdict(c)} | {integer(c['diff_int'])} | {c['top']} |")
    return '\n'.join(rows)

def modp_list(cases):
    w = max(len(c['name']) for c in cases)
    return '\n'.join(f"{c['name']:{w}s}  0x{c['diff_mod_p']:064x}" for c in cases)

def group(cases, prefix):
    return [c for c in cases if c['name'].startswith(prefix)]

def all_(cases, prefix, pred):
    g = group(cases, prefix); assert g; return all(pred(c) for c in g)

acc = lambda c: c['built'] == 'yes' and verdict(c) == 'ACCEPTED'
rej = lambda c: c['built'] == 'yes' and verdict(c) == 'REJECTED'
refused = lambda c: c['built'].startswith('no (prover returned Err(AcProveError(InconsistentWitness)))')

# ---- facts the wording below relies on; the script stops if a run does not match them
for cases in (rel, da):
    assert all_(cases, 'c1_', lambda c: acc(c) and c['diff_int'] == c['a'] and c['top'] < FIX and c['value_is'] == 'S')
    assert all_(cases, 'c4_', lambda c: acc(c) and c['diff_int'] == c['a'] + q and c['value_is'] == 'S+q')
    assert all_(cases, 'c5_', lambda c: acc(c) and c['diff_int'] == c['a'] and c['top'] < FIX)
    assert all_(cases, 'c3_', lambda c: c['value_is'] == 'S+q' and c['top'] >= FIX)
assert all_(rel, 'c3_', rej) and all_(da, 'c3_', refused)
for cases in (rel, da):
    assert all_(cases, 'c1_', lambda c: c['top'] in (57, 58) and c['source'] == 'library')
    assert all_(cases, 'c5_', lambda c: c['source'].startswith('library (it has no weight') and c['lib_mod'] == 'no')
    assert all_(cases, 'c3_', lambda c: c['top'] == 245) and all_(cases, 'c4_', lambda c: c['top'] == 245)
    assert [(c['name'], acc(c)) for c in group(cases, 'x_')] == [('x_fix_S_253x2p64', True), ('x_fix_S_254x2p64', False), ('x_fix_S_253', True), ('x_fix_S_252', False)]
assert all_(rel, 'x_fix_S_254', rej) and all_(rel, 'x_fix_S_252', rej) and all_(da, 'x_fix_S_254', refused) and all_(da, 'x_fix_S_252', refused)
assert all_(rel, 'sanity_', rej) and all_(da, 'sanity_', refused)
assert all(c['as_expected'] == 'yes' for c in rel + da), [c['name'] for c in rel + da if c['as_expected'] != 'yes']
assert not any(c['panics'] for c in rel + da)
for s in (srel, sda):
    assert s['total'] == 10002 and not any(s[k] for k in ('bad_sum', 'high', 'modulus', 'other', 'unusable', 'panicked'))
rejected_how = set(c['verify'] for c in rel if rej(c))
assert rejected_how == {'REJECTED (verify()=Ok batch_c1=false batch_c2=true)'}, rejected_how
extras_template = (out / 'tools/extras-section.md').read_text()
c5src = '\n'.join(f"- `{c['name']}`: {c['source']}." for c in group(rel, 'c5_fix_a'))
xsrc = '\n'.join(f"- `{c['name']}` (S = {integer(c['S'])}): digits from {c['source']}; library added the modulus: {c['lib_mod']}; top index {c['top']}." for c in group(rel, 'x_'))
extras = extras_template.replace('@@SANITY@@', table(rel, 'sanity_')).replace('@@TABLE@@', table(rel, 'x_')).replace('@@SOURCES@@', xsrc)
rand = ', '.join(str(c['a']) for c in group(rel, 'c1_honest_fix_a_rand'))

R = f"""AI DISCLAIMER: All of the text in this file was generated by AI.

# fcmp-digit-tests-amount: report

CONFIDENTIAL, lab only, for the owner. Nothing here was posted, sent or pushed anywhere. This is
the amount-shaped follow-up to `../digit-tests/out/REPORT.md`. Passing tests are evidence, not
proof; the wording below is kept to what was run.

## Results, one line per case

Release build. Every case in the brief came out as the brief expected.

1. Honest amounts with the fix (a = 0, 1, 2^64 - 1 and 5 random): all 8 built and ACCEPTED,
   v - 2^64 = a, highest non-zero digit index 57 or 58, none at 65 or above.
2. Decomposition sweep (10,000 random S in [2^64, 2^65) plus both ends, no proofs): 0 with digit
   sum other than {N}, 0 with weight at index 65 or above, 0 where the library added the modulus,
   0 without a usable divisor.
3. Digits for S + q, with the fix (a = 0, 1, 2^64 - 1): the library built all 3 proofs in the
   release build and verify REJECTED all 3. In the debug-assertions build the prover refused all 3
   (`AcProveError::InconsistentWitness`), so there was no proof.
4. Digits for S + q, without the fix: all 3 built and ACCEPTED, with v - 2^64 = a + q, which is
   not a. The fix is needed in this shape.
5. With the fix and no range proof (a = 2^64, 2^64 + 1000, 200 * 2^64, -1): all 4 built and
   ACCEPTED, with v - 2^64 equal to those values. The circuit on its own does not bound a to
   [0, 2^64) on either side.

"v" is the value of the ordinary variable that the mode-1 linear constraint ties to the digits.
It is a private witness; I report it from the prover's log of the committed digits. In every
REJECTED case `Fcmp::verify` returned `Ok` and the C1 batch verifier returned false.

## Parameters

- NUM_BITS = {N}.
- q = 0x{q:064x} (scalar field of the leaf curve, Ed25519).
- p = 0x{p:064x} (2^255 - 19, the field of the C1 circuit).
- The fix: {N - FIX} linear constraints d_i = 0 for i >= {FIX} (i = 65 .. 252).
- With the fix and digit sum {N}, the integer S is at most {N} * 2^64 = {hex(N * T64)} < q.
  Checked in the test and in Python.
- S = a + 2^64; the amount is read as a = v - 2^64.

## Setup

- Code: monero-oxide fcmp++ 676a83a1cdcc from the kit tarball, then three patches in this order:
  `fcmps-measure-v2.patch`, `fcmps-digit-tests.patch` (unchanged from the previous job, same
  sha256), `fcmps-digit-tests-amount.patch` (new, an extension applied on top). Input hashes as
  seen on the build machine, the same for both runs:

```
{kit}
```

- Machine: machine-b only, in `~/musings-jobs/fcmp-digit-tests-amount/`. Nothing was built or run on
  the hub. No sudo, no services, monerod untouched.
- Toolchain: `{rustc}` (RUSTUP_TOOLCHAIN=1.99.1).
- Commands, per run: `cargo test --release --locked --offline -p full-chain-membership-proofs
  --lib tests::digit_amount_sweep -- --exact --ignored --nocapture --test-threads=1`, then the
  same with `tests::digit_amount_cases`. Under `nice -n 10` and `systemd-run --user --scope -p
  MemoryMax=6G` (it worked). `--offline` worked; nothing was fetched. Runner: `tools/run.sh`.
- Two runs: release, and release with `CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true` (separate
  target directory). They ran at the same time on machine-b. Each run drew its own random values.
- Shape of each proof: 1 input, 8 layers, mode 1, C1 padded to 512 rows (272 used), C2 128.
  The previous job used 2 inputs; 1 input is used here to shorten the run.
- The sweep used 12 threads.

## How the amount shape sits in the harness

The harness asserts X + s G = t T (`incomplete_add_pub(X, s G, t T)` asserts a + b = c), where s
is the digit-tied scalar. As the brief says, S is on s and k_a is on t. The new patch makes t
settable per case; it was a fixed constant before. Each case draws a fresh random k for t and
uses the public point X = k T - S G.

Read with the design's names (H for the harness's G, G for the harness's T, k_a = -k), this is
-X = C_a + 2^64 H = k_a G + S H: the design's opening with the public point negated. G and T are
the test parameters' random points, not Monero's real generators.

What the new patch changes (`fcmps-digit-tests-amount.patch`):

- `crypto/fcmps/src/lib.rs`: one new knob field, `t`, and its use in the prover (9 added lines).
- `crypto/fcmps/src/tests.rs`: the two new `#[test] #[ignore]` functions and their helpers, and
  `t: None` in the previous test so that it still compiles and behaves as before.

The fix (`fix_k`), the caller-chosen digits and the optional public-v constraint are the
previous patch's code, unchanged.

## Case 1: honest amounts, with the fix

Digits: the library's own `ScalarDecomposition::new(S)`. Random amounts in the release run:
{rand}.

{table(rel, 'c1_')}

## Case 2: decomposition sweep, no proofs

For each S the test ran the library's `ScalarDecomposition::new(S)`, summed the digits, compared
the exact integer value of the digits with S and with S + q, and called the library's
`scalar_mul_divisor(generator).normalize_x_coefficient()`. "Usable" means that call returned
`Some`, which is the x coefficient being non-zero (`crypto/divisors/src/poly/mod.rs:182-185`;
`audits/divisors/README.md:59-62`). The generator is one random Ed25519 point per run, logged in
the `SWEEP_PARAM` line. It is not Monero's H.

| | Release run | Debug-assertions run |
|---|---|---|
| S checked (10,000 random + 2^64 and 2^65 - 1) | {srel['total']} | {sda['total']} |
| Distinct S | {srel['distinct']} | {sda['distinct']} |
| Digit sum not {N} | {srel['bad_sum']} | {sda['bad_sum']} |
| Weight at index 65 or above | {srel['high']} | {sda['high']} |
| Library added the modulus (integer value S + q) | {srel['modulus']} | {sda['modulus']} |
| Integer value neither S nor S + q | {srel['other']} | {sda['other']} |
| No usable divisor | {srel['unusable']} | {sda['unusable']} |
| Divisor code panicked | {srel['panicked']} | {sda['panicked']} |
| Highest non-zero index, min to max | {srel['top_min']} to {srel['top_max']} | {sda['top_min']} to {sda['top_max']} |

Nothing to report under any of the four headings the brief asks for. Every S and its result is
one `SWEEP i=` line in `sweep-stderr.log`. The two runs used different random S and different
generators, so together they cover {srel['total'] + sda['total'] - 4} random S plus the two ends twice.

## Case 3: digits for S + q, with the fix

Digits: caller-chosen for the integer S + q, made as in test 1 of the previous job (binary form
of S + q, weight moved down from the highest non-zero digit until the digit sum is {N}). The
library built the divisor for them without refusing anything, as before.

{table(rel, 'c3_')}

Which of "rejected" and "impossible to build": in the release build the proofs were built and
verify rejected them. In the debug-assertions build the prover returned
`AcProveError::InconsistentWitness` and there was no proof to verify (table further down). No
digit vector for S + q can satisfy the fix: with all weight below index 65, S + q would need a
digit sum of more than 2^{(q >> 64).bit_length() - 1} (arithmetic, q / 2^64).

## Case 4: digits for S + q, without the fix

{table(rel, 'c4_plus_q_nofix_a')}

The same again with one more public linear constraint v = (S + q) mod p (my addition, so that
the verifier's own circuit states the value of v):

{table(rel, 'c4_plus_q_nofix_vpub')}

Here q = {q}.

## Case 5: what the circuit allows on its own (with the fix, no range proof)

{table(rel, 'c5_fix_a')}

The same again with one more public linear constraint v = S (my addition):

{table(rel, 'c5_fix_vpub')}

Where the digits came from. In all four the library's own decomposition of S already had no
weight at index 65 or above, so the prover code path is the honest one, fed an out-of-range S:

{c5src}

Nothing was rejected and nothing failed to build in this case.

## v - 2^64 mod p, every case (release run)

```
{modp_list(rel)}
```

The integer and the mod-p value agree in every case (checked in Python). For a = -1 the mod-p
value is p - 1. For the S + q cases it is a + q, which is below p.

## Extra cases, not in the brief

{extras}
## Debug-assertions run

The same tests, with the library's debug assertions compiled in. This includes the prover's own
check that the witness satisfies every constraint
(`crypto/generalized-bulletproofs/src/arithmetic_circuit_proof.rs:270-336`) and the divisor
code's assertions. Fresh random amounts and masks.

| Test case | a | Built | Verify | v - 2^64 (integer) | Top index |
|---|---|---|---|---|---|
""" + '\n'.join(f"| `{c['name']}` | {integer(c['a'])} | {built(c)} | {verdict(c)} | {integer(c['diff_int'])} | {c['top']} |" for c in da) + f"""

Same outcomes as the release run, except that every case the release verifier rejected is here
refused by the prover (`Err(AcProveError(InconsistentWitness))`) before a proof exists. All the
accepted cases, including cases 4 and 5, passed the prover's constraint-by-constraint check: by
the library's own check those witnesses satisfy every constraint of the circuit as built for
that case. No panic and no assertion failure occurred in either run.

## Did the library refuse to build anything?

- Release run: no. All {len(rel)} proofs were built. There is no refusal file:line to report.
- Debug-assertions run: the prover refused {sum(1 for c in da if c['built'] != 'yes')} cases, all with
  `AcProveError::InconsistentWitness`, returned from
  `crypto/generalized-bulletproofs/src/arithmetic_circuit_proof.rs` inside the
  `#[cfg(debug_assertions)]` block at lines 270-336. The reason is that the witness does not
  satisfy the circuit's constraints: the fix constraints d_i = 0 for the digits at index 65 and
  above (case 3 and the two extras), or the public-v constraint (the sanity case). The log does
  not say which line returned the error; line 333 (a constraint does not evaluate to zero) is my
  inference, since the commitment checks at lines 274 and 280 pass in the cases that built.
  These are the same cases the release verifier rejected.
- The divisor code (`scalar_mul_divisor`, `new_divisor`, `normalize_x_coefficient`) refused
  nothing in any case or in the sweep.

## Assertions bypassed

None. No assertion was removed, edited or worked around in either patch.

## Scope: what was and was not shown

Run and measured (both runs): everything in the tables above.

Not shown, and not claimed:

- That the fix is sufficient in general. Case 3 is three amounts and one way of making the
  digits. The general argument needs (A) from the previous brief (digits are non-negative
  integers with sum at most the divisor's capacity), which is recalled and not proven here.
- That honest amounts always decompose within the fix. Case 2 found no exception in
  {srel['total'] + sda['total']} checks; the argument for all S in [2^64, 2^65) (bits only up to index 64, weight
  only moves down, S >= {N} so the modulus is never added) is from reading
  `crypto/divisors/src/lib.rs:287-420`, not from an exhaustive run.
- That every honest S has a usable divisor. None failed here, for two random generators.
  Usability depends on the generator, and Monero's H was not used.
- Anything about upstream FCMP++ itself. The linear tie of the digits to a variable exists only
  in the measurement harness. Upstream's audit notes already say its discrete-log
  representations are malleable (`audits/divisors/README.md:62-64`).

## Open issues

1. (A) is not proven. The fix's soundness in this shape rests on it.
2. Case 5 shows the circuit alone accepts amounts outside [0, 2^64), on both sides. The range
   proof on C_a has to enforce both bounds; nothing in this harness does.
3. The exact set of v the fix allows was probed only at the points in "Extra cases". By
   arithmetic, with digit sum exactly {N} it is {N} <= S <= {N} * 2^64. The upper bound for any
   prover needs (A). Whether a prover can use a smaller digit sum, and so an S below {N}, was not
   explored; the library always uses exactly {N}.
4. The generators are the test's random points. The usability result of the sweep should be
   repeated with the real H if it matters for the design.
5. Proofs used 1 input and 8 layers; each run is one draw of the random amounts and masks.
6. v is a private witness in the brief's cases. Cases with the public-v constraint are my
   addition.

## Files

- `fcmps-digit-tests-amount.patch`: the new patch. `fcmps-digit-tests.patch`: the previous one,
  unchanged (sha256 403964fc...).
- `rustc-version.txt`.
- `release-run/`, `debug-assertions-run/`: `sweep-stderr.log` and `cases-stderr.log` (the full
  logs, including every digit vector on the `AMOUNT_DIGITS` and `DIGIT_TEST P` lines), stdout
  logs, `build.log`, `info.txt`, patch logs, exit codes, input hashes.
- `tools/`: `run.sh`, `check_amount_logs.py` and its two outputs, `make_amount_report.py`,
  `extras-section.md`, `apply_edits_amount.py` and `amount_tests_append.rs` (how the patch was
  produced).
- `SHA256SUMS`: over every file here, made last.
"""
(out / 'REPORT.md').write_text(R)
print('REPORT.md written,', len(R.splitlines()), 'lines')
