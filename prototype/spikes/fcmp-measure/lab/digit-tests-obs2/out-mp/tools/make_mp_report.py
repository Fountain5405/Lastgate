# Builds REPORT.md for fcmp-digit-tests-obs2-mp from the run logs (text processing and integer
# arithmetic only). Usage: python3 -I -B make_mp_report.py <out dir>
import re, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from check_mp_logs import parse, p, q, N, FIX, T64, MINUS_ONE
out = pathlib.Path(sys.argv[1])
rel = parse(out / 'release-run/mp_cases-stderr.log')
da = parse(out / 'debug-assertions-run/mp_cases-stderr.log')
assert [c['name'] for c in rel] == [c['name'] for c in da] and len(rel) == 27
kit = (out / 'release-run/inputs.sha256').read_text().strip()
assert kit == (out / 'debug-assertions-run/inputs.sha256').read_text().strip()
rustc = (out / 'rustc-version.txt').read_text().strip()
R = {c['name']: c for c in rel}
D = {c['name']: c for c in da}
hx = lambda n: '0x' + format(n, '064x')

c1 = [c['name'] for c in rel if c['name'].startswith('mp1_')]
c2 = [c['name'] for c in rel if c['name'].startswith('mp2_')]
c3 = [c['name'] for c in rel if c['name'].startswith('mp3_')]
cx = [c['name'] for c in rel if c['name'].startswith('mpx_')]
assert (len(c1), len(c2), len(c3), len(cx)) == (12, 12, 2, 1)
c1_built = [n for n in c1 if not R[n]['no_vector']]; c2_built = [n for n in c2 if not R[n]['no_vector']]
c1_minus = [n for n in c1_built if R[n]['minus_ones']]; c1_pos = [n for n in c1_built if not R[n]['minus_ones']]

# Facts the text states; each is asserted from the logs
for run in (R, D):
    for n in ('mp1_amount_m1_j0_zero', 'mp2_amount_fix_m1_j0_zero'):
        assert run[n]['no_vector'] and 'm p is odd' in run[n]['reason']
    assert [n for n in c1 + c2 if run[n]['no_vector']] == ['mp1_amount_m1_j0_zero', 'mp2_amount_fix_m1_j0_zero']
    for n in c1_built + c3:
        assert run[n]['outcome'] == 'ACCEPTED' and 'verify()=Ok batch_c1=true batch_c2=true' in run[n]['verify'] and not run[n]['fix'], n
    assert not any(c['panics'] for c in run.values() if not c['no_vector'])
    for c in run.values():
        if not c['no_vector']:
            assert c['divisor_points'] == 253 and c['divisor_sizes'] == (1, 125, 126), c['name']
for n in c2_built + cx:
    assert R[n]['outcome'] == 'REJECTED' and 'verify()=Ok batch_c1=false batch_c2=true' in R[n]['verify'] and R[n]['prover_logged'], n
    assert D[n]['built'] == 'no (prover returned Err(AcProveError(InconsistentWitness)))', n
for n in c2_built:
    assert R[n]['fix'] and R[n]['digits'] == R[n.replace('mp2_amount_fix_', 'mp1_amount_')]['digits'], n
assert len(c1_built) == 11 and len(c1_minus) == 5 and len(c1_pos) == 6 and len(c2_built) == 11
assert all(R[n]['minus_ones'] == 1 for n in c3) and R[cx[0]]['minus_ones'] == 0 and R[cx[0]]['keep']
assert R[cx[0]]['e'] == R['mp1_amount_m1_j64_zero']['e']
for c in rel:      # the deterministic inputs are the same in both runs
    if not c['no_vector']:
        assert (c['digits'], c['v'], c['fix']) == (D[c['name']]['digits'], D[c['name']]['v'], D[c['name']]['fix']), c['name']
min_sum = [-(-(m * p) // 2**64) for m in (1, 2)]
assert all(s > 2**188 for s in min_sum)

def built(c):
    if c['no_vector']:
        return 'no: no such digits'
    if c['built'] == 'yes':
        return 'yes'
    m = re.fullmatch(r'no \(prover returned (.*)\)', c['built'])
    assert m, c['name']
    return f'no: `{m[1]}`'

def verdict(c):
    return c['verify'].split(' ')[0] if c['built'] == 'yes' else 'not run'

def dj(c):
    if c['d_j'] == MINUS_ONE: return 'q - 1'
    return str(c['d_j'])

def mp_name(m): return 'p' if m == 1 else f'{m}p'

def table(names, amount):
    val = 'v - 2^64' if amount else 'v'
    rows = [f'| Test case | m | j | e_j | d_j | Built | Verify | {val} (integer) | {val} mod p |', '|---|---|---|---|---|---|---|---|---|']
    for n in names:
        c = R[n]
        if c['no_vector']:
            rows.append(f"| `{n}` | {c['m']} | {c['j']} | 0 wanted | - | no: no such digit vector | not run | - | - |")
            continue
        tail = ' - 2^64' if amount else ''
        if c['keep']:
            integer, modp = f"{mp_name(c['m'])}{tail}", (f'p - 2^64' if amount else '0')
            assert (c['v'] - (T64 if amount else 0)) % p == (p - T64 if amount else 0)
        else:
            integer, modp = f"{mp_name(c['m'])} - 2^{c['j']}{tail}", f"p - 2^{c['j']}{tail}"
        rows.append(f"| `{n}` | {c['m']} | {c['j']} | {c['e_j']} | {dj(c)} | {built(c)} | {verdict(c)} | {integer} | {modp} |")
    return '\n'.join(rows)

def hex_table():
    rows = ['| Test case | v (circuit field, hex) | v - 2^64 (hex) |', '|---|---|---|']
    for n in c3 + c1_built + cx:
        c = R[n]
        rows.append(f"| `{n}` | `{hx(c['v'])}` | `{hx(c['v'] - T64)}` |")
    return '\n'.join(rows)

def appendix():
    lines = []
    for n in c3 + c1_built + cx:
        c = R[n]
        items = ' '.join((f'{i}:q-1' if x == MINUS_ONE else f'{i}:{x}') for i, x in c['nz'])
        lines.append(f"- `{n}` ({len(c['nz'])} non-zero digits, {c['above_fix']} of them at index 65 or above; e_{c['j']} = {c['e_j']}): {items}")
    return '\n'.join(lines)

def da_table():
    rows = ['| Test cases | Release build | Debug-assertions build |', '|---|---|---|']
    groups = [('Case 3, scalar shape, no fix (2)', c3), ('Case 1, amount shape, no fix, with a q - 1 digit (5)', c1_minus),
              ('Case 1, amount shape, no fix, e_j >= 1 (6)', c1_pos), ('Negative control, not in the brief (1)', cx),
              ('Case 2, the same witnesses with the fix (11)', c2_built),
              ('m = 1, j = 0, e_0 = 0 (2: one in case 1, one in case 2)', ['mp1_amount_m1_j0_zero', 'mp2_amount_fix_m1_j0_zero'])]
    for label, names in groups:
        def cell(run):
            kinds = sorted({(built(run[n]), verdict(run[n])) for n in names})
            assert len(kinds) == 1, (label, kinds)
            return f'built: {kinds[0][0]}; verify: {kinds[0][1]}'
        rows.append(f'| {label} | {cell(R)} | {cell(D)} |')
    return '\n'.join(rows)

def seconds(run):
    return re.search(r'finished in ([0-9.]+)s', (out / run / 'mp_cases-stdout.log').read_text())[1]

warn = (out / 'release-run/build.log').read_text()
assert warn.count('warning: variable does not need to be mutable') == 1 and 'error' not in warn.replace('IpProveError', '').replace('AcProveError', '').lower().replace('errors', '')

text = f'''AI DISCLAIMER: All of the text in this file was generated by AI.

# fcmp-digit-tests-obs2-mp: report

CONFIDENTIAL, lab only, for the owner. Nothing here was posted, sent or pushed anywhere. This is
the addendum to `../out/REPORT.md`: the variant that report's open issue 1 left unbuilt. Passing
tests are evidence, not proof; the wording below is kept to what was run, and what I only
inferred is marked as inferred.

## Letters

As in the obs2 brief and report, and the other way round from my first two reports:

- p = 2^252 + 27742317777372353535851937790883648493 is the prime order of the Ed25519 group (the
  scalar order).
- q = 2^255 - 19 is the circuit field, where the digits live.
- "-1" as a digit is the circuit-field element q - 1 = `{hx(MINUS_ONE)}`.
- G is the generator the digits are tied to (the brief's H in the amount shape; the harness's
  `params.G`). NUM_BITS = {N}.
- e is a vector of ordinary non-negative digits with integer value m p. d is the committed digit
  vector: d_i = e_i for i != j and d_j = e_j - 1 in the circuit field.
- v = sum 2^i d_i in the circuit field, the value of the variable the harness ties to the digits.

## Results, one line per case

Both builds. Every case came out as the addendum expected.

1. Case 1, amount shape, no fix (m = 1, 2; j = 0, 64, 100; e_j = 0 and e_j >= 1): 11 of the 12
   sub-cases could be built, and all 11 were ACCEPTED, in the release build and in the
   debug-assertions build. 5 of them have a real -1 digit (d_j = q - 1). In all 11,
   v - 2^64 = m p - 2^j - 2^64 as an integer, which is p - 2^j - 2^64 mod p. The 12th sub-case
   (m = 1, j = 0, e_0 = 0) does not exist: p is odd, so e_0 is odd in every digit vector with value
   p.
2. Case 2, the same 11 witnesses with the fix (d_i = 0 for i >= 65): REJECTED, all 11, in the
   release build; in the debug-assertions build the prover refused all 11
   (`AcProveError::InconsistentWitness`). Which of the brief's two outcomes: both. A witness of
   this kind that satisfies the fix is impossible to build (arithmetic below, not a library
   refusal), and the ones that can be built are rejected.
3. Case 3, scalar shape, no fix (m = 2, j = 0 and m = 1, j = 100, each with a real -1 digit): both
   ACCEPTED in both builds. v = 2p - 1 and v = p - 2^100.

One negative control that is not in the brief: the witness of `mp1_amount_m1_j64_zero` with d_64
left at 0 instead of q - 1 was REJECTED. So in that witness the -1 digit is what makes the proof
verify.

This confirms what open issue 1 of `../out/REPORT.md` inferred: at this pin, without the fix,
verify accepts a digit vector that contains the circuit-field element q - 1. No library
assertion fired and nothing panicked, in either build.

## Parameters

- Pin: monero-oxide 676a83a1cdcc574241025cca099c560e2899b498, from the kit tarball.
- The claimed points are on Ed25519; the circuit is the C1 (Selene) circuit. NUM_BITS = {N}.
- Fix: d_i = 0 for i >= {FIX} ({N - FIX} constraints), as in fcmp-digit-tests-amount.
- p = `{hx(p)}`
- 2p = `{hx(2 * p)}`
- q = `{hx(q)}`
- m = 1 and m = 2. j = 0, 64, 100. P = -2^j G in every case.
- Harness: `MEASURE_MODE=1`, `EXTRA_ROWS=19`, 1 input, 8 layers. The harness asserts X + P = t T
  in the circuit. Scalar shape: the fixed t of fcmp-digit-tests. Amount shape: a fresh random
  mask for every case.

## Setup

- Built and run on machine-b only, in `~/musings-jobs/fcmp-digit-tests-obs2-mp/`, under `nice -n 10`
  and `systemd-run --user --scope -p MemoryMax=6G`, with
  `cargo test --release --locked --offline`. Nothing was built or run on the hub. Nothing was
  fetched.
- Toolchain: `{rustc}` (`RUSTUP_TOOLCHAIN=1.99.1`).
- Inputs (sha256, the same in both runs):

```
{kit}
```

- The new patch `fcmps-digit-tests-obs2-mp.patch` applies on top of the kit tarball,
  `fcmps-measure-v2.patch`, `fcmps-digit-tests.patch`, `fcmps-digit-tests-amount.patch` and
  `fcmps-digit-tests-obs2.patch`, in that order. The older patches are unchanged (the hashes above
  are the ones in the earlier reports). It only appends test code to `crypto/fcmps/src/tests.rs`.
  It uses the by-hand claim path that the obs2 patch added.
- One test, `#[test] #[ignore]`, run by name: `tests::digit_obs2_mp_cases`
  ({seconds('release-run')} s in the release build, {seconds('debug-assertions-run')} s in the debug-assertions build).
- Two runs: `release-run/` (release profile) and `debug-assertions-run/` (release profile with
  `CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true`). Each was run once; there were no failed or
  stopped runs. The build log has one `unused_mut` warning in my test code.
- `target` on machine-b was deleted afterwards. The monerod on machine-b was not touched.

## How the witnesses were made

1. The digits e. The library's decomposition takes a scalar, and m p is the scalar 0, for which
   `ScalarDecomposition::new` returns `None` (`crypto/divisors/src/lib.rs:288-290` at the pin;
   the test logs it). So e was built by hand, as the brief allows. It starts from
   `digit_vector_for_integer` of the first job: the binary form of the integer m p, with the top
   weight moved down one index at a time until the digit sum is {N}. To get e_j = 0 or e_j >= 1 the
   test then moves weight between neighbouring indices, (e_i - 1, e_(i-1) + 2) or
   (e_i - 2, e_(i+1) + 1), which keeps the value, and brings the digit sum back to {N} the same
   way without touching index j. The checker confirms for every case, from the logged digits:
   value exactly m p, digit sum {N}, and e_j as wanted.
2. The point is P = -2^j G.
3. The committed digits are d_i = e_i for i != j and d_j = e_j - 1 in the circuit field. With
   e_j = 0 that is q - 1; with e_j = 1 it is 0; with e_j = 2 it is 1.
4. The divisor is the library's `ec_divisors::new_divisor` on the multiset of e points (e_i copies
   of 2^i G, {N} points, which sum to the identity), then the library's `normalize_x_coefficient`.
   It returned a polynomial in every case (1 y coefficient, 125 yx coefficients, 126 x
   coefficients). The point -P is not passed in separately: it is the table entry 2^j G, and its
   one zero is already among the e_j copies when e_j >= 1. When e_j = 0 the divisor has no zero
   at 2^j G at all.
5. The point, the digits and the divisor go through the by-hand path of the obs2 patch: the
   library's own tape function takes the divisor (its assertion at `crypto/fcmps/src/tape.rs:178`
   passed), and the digits are written over the committed digit words.

## Case 3: scalar shape, no fix

{table(c3, False)}

## Case 1: amount shape, no fix

{table(c1, True)}

- With m = 1 the value v = p - 2^j is the value an honest proof for the scalar -2^j carries (the
  control of `../out/REPORT.md`, case 3 there, measured it for j = 0 and 63). With m = 2 it is
  that value plus p, the family the first job measured.
- In the sub-cases with e_j >= 1, every committed digit is an ordinary small integer. They differ
  from the library's own witness only in the digit vector (digit sum 252 in d, and one zero less
  in the divisor); they are here as the brief asked, and they work as positive controls.

## Negative control (not in the brief)

{table(cx, True)}

The same e, divisor and point as `mp1_amount_m1_j64_zero`; only d_64 differs (0 instead of q - 1).

## Case 2: amount shape, with the fix

{table(c2, True)}

- The digits are the same as in case 1 (checked). Each witness has between
  {min(R[n]['above_fix'] for n in c2_built)} and {max(R[n]['above_fix'] for n in c2_built)} non-zero digits at index 65 or above, so the fix's constraints d_i = 0 for
  i >= 65 do not hold, and the proofs are rejected. For j = 100 with e_100 = 0, the digit
  d_100 = q - 1 breaks the fix by itself as well.
- Could a witness of this kind satisfy the fix? Not by arithmetic (inferred, not run): with
  d_i = 0 for all i >= 65, the digits e would have to carry the whole value m p at indices
  below 65 (for j < 65), which needs a digit sum of at least m p / 2^64, more than 2^188. The
  divisor words in the tape hold a polynomial for at most 254 points (127 x coefficients,
  `crypto/fcmps/ec-gadgets/src/dlog.rs:43`). The test's own helper for
  such digits (`amount_digits_capped`, from the amount job) returned `None` for p and for 2p.
  This is not a refusal by the library; no library code was asked.

## Values in hex (release run)

{hex_table()}

In every case the value is below q, so the circuit-field element and the integer are the same
number. v is from the prover's own log of the committed digits.

## Debug-assertions run

Same patch, same cases.

{da_table()}

In the debug-assertions build the prover checks its own witness against every constraint before
it makes a proof (`crypto/generalized-bulletproofs/src/arithmetic_circuit_proof.rs:270-336`,
compiled only under `cfg(debug_assertions)`). The witnesses of cases 1 and 3 passed that check,
for the challenges drawn. The digits and v of every case are the same in both runs (checked).

## Where something was not built

| What | Where | Reason |
|---|---|---|
| The library's decomposition for m p | `crypto/divisors/src/lib.rs:288-290` | m p is the scalar 0; `ScalarDecomposition::new` returns `None`. Digits built by hand instead, as the brief allows |
| m = 1, j = 0, e_0 = 0 (2 sub-cases) | the test's `mp_digits` | no such digit vector: p is odd. Not a library refusal |
| Case 2 in the debug-assertions build (11) and the negative control (1) | `crypto/generalized-bulletproofs/src/arithmetic_circuit_proof.rs:270-336` | the prover's witness check returns `InconsistentWitness` |

## Assertions bypassed

None was removed, disabled or changed, and none fired. As in the obs2 job, the by-hand path does
not call `ScalarDecomposition::new` or `OBlind::new` for the digit-tied claim, and it writes the
digits over the committed words after the tape call (the tape gets a placeholder vector of zeros,
which passes its length assertion at `tape.rs:124`). The divisor comes from the library's public
`new_divisor` and `normalize_x_coefficient`, and passes the tape's `tape.rs:178`.

## Why these witnesses are accepted (inferred)

My reading of the gadget, as an argument; the runs above are the evidence.

- The gadget's last constraint is lhs = sum w_i d_i + w(-P), where w_i is the challenge weight of
  table entry i and w(-P) is the same expression for the point -P
  (`crypto/fcmps/ec-gadgets/src/dlog.rs:466-468`, `528-556`).
- With -P = 2^j G, w(-P) = w_j, so the right side is sum w_i d_i + w_j = sum w_i e_i.
- The left side, for the divisor of the e points, is also sum w_i e_i. So the constraint holds
  for every challenge. The circuit never sees e; it only sees d, and nothing in it requires d_j to
  be a small non-negative integer.
- This is Observation 2's cancellation with a non-constant divisor. The fixed x coefficient, which
  blocked the constant divisor D = 1 in `../out/REPORT.md`, does not block it.

## Scope: what was and was not shown

- Shown by running: 13 witnesses of this kind (7 with a real -1 digit) were accepted without the
  fix, in both builds. The same 11 amount-shape witnesses were rejected with the fix. One negative
  control was rejected.
- The accepted values are all of the form (p - 2^j) + (m - 1) p, that is, the honest value for
  the scalar -2^j, or that plus p. The -1 digit produced no v outside the family the first job
  already measured. That holds for the 13 cases run; that it holds for every such witness is
  inferred.
- Not shown: that the fix excludes every witness with a q - 1 digit. The argument for that is
  arithmetic on the size of the divisor, given above and marked as inferred.
- Only m = 1 and 2, j = 0, 64 and 100, one digit vector per sub-case, one run per build, with
  fresh random masks, tree and challenges. Only the Ed25519 claim in the C1 circuit.
- I did not read the zkSecurity note; I worked from the two briefs.

## Open issues

1. Without the fix, a committed digit can be q - 1 and the proof verifies. Any use of the digits
   that reads them as small non-negative integers one by one (rather than through the weighted
   sum v) would be wrong for such a witness. The harness only uses v. In my reading for the first
   job, upstream uses the digit variables only in the discrete-log gadget and in the i_blind
   u/v sharing (`crypto/fcmps/src/circuit.rs:131-134`); I did not re-check that for this job.
2. With the fix, the claim that no such witness exists rests on arithmetic (the digit sum a
   divisor of at most 254 points can carry), not on a run. A run can only show rejections of the
   witnesses I built.
3. The amount value. For m = 1 the accepted v - 2^64 is p - 2^j - 2^64, a huge value that the fix
   or a range proof must exclude. This is not new: the amount job showed digits for S plus the
   group order accepted without the fix, and showed that the circuit alone does not range-limit
   the amount.
4. Digit vectors with a digit sum other than {N}, more than one -1 digit, and -P at a table
   entry of a different generator were not tried.
5. The addendum says "any machine except the hub"; the coordinator said machine-b only. I used machine-b.

## Appendix: the committed non-zero digits (release run)

Index:value, d_0 side first, values in decimal except q-1. Case 2 used the same digits as case 1.

{appendix()}

## Files

- `fcmps-digit-tests-obs2-mp.patch`: the new patch. `fcmps-digit-tests.patch`,
  `fcmps-digit-tests-amount.patch` and `fcmps-digit-tests-obs2.patch`: unchanged copies of the
  earlier patches.
- `release-run/`, `debug-assertions-run/`: full logs (`build.log`, `mp_cases-stderr.log`,
  `mp_cases-stdout.log`, exit codes, `info.txt`, `inputs.sha256`, patch logs,
  `rustc-version.txt`).
- `rustc-version.txt`.
- `tools/`: `run.sh` (the runner on machine-b), `mp_tests_append.rs` (the test code the patch
  appends), `check_mp_logs.py` (independent arithmetic check) with its two outputs,
  `make_mp_report.py` (builds this report from the logs and asserts every stated count).
- `SHA256SUMS`: over every file here, written last.
'''
(out / 'REPORT.md').write_text(text)
print('REPORT.md written,', len(text.splitlines()), 'lines')
