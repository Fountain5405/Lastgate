#!/usr/bin/env bash
# LAB ONLY (large many-core machine; timings do not matter): never run this on a development machine. It runs the sharded
# ignored tests, up to JOBS at a time, then sums the SHARD lines per test and checks the bands on the sums.
# Usage: GIT_COMMIT=<commit> [SHARDS=<n>] [JOBS=<n>] jobs/lab-d3b-shards.sh [--dry-run]
#        jobs/lab-d3b-shards.sh --sum <results dir> <shards>     (only the summing step, on an earlier run's files)
# SHARDS: shards per sharded test (default: the number of cores). JOBS: processes at a time (default: SHARDS).
# Results go to results/$GIT_COMMIT-d3b-shards/.
# Exit code 1 if the build fails, a shard exits non-zero or a band fails; bands.txt holds a PASS or FAIL line per test.
set -euo pipefail
cd "$(dirname "$0")/.."

# sum_bands <dir> <shards>: sum the SHARD lines of <dir>/shards/*.out per test, check the bands, write <dir>/bands.txt.
sum_bands() {
  local dir="$1" shards="$2" code=0
  cat "$dir"/shards/*.out 2>/dev/null | awk -v shards="$shards" '
    function verdict(t, ok, what) { printf "%s %s: %s\n", ok ? "PASS" : "FAIL", t, what; if (!ok) bad = 1 }
    # libtest (--test-threads=1) prints "test <name> ... " first, so the SHARD line starts mid-line.
    match($0, /SHARD [A-Za-z0-9_]+ [0-9]+\/[0-9]+ [0-9]+ [0-9]+/) {
      split(substr($0, RSTART, RLENGTH), f, " ")
      if (!((f[2], f[3]) in seen)) { seen[f[2], f[3]] = 1; n[f[2]]++; a[f[2]] += f[4]; b[f[2]] += f[5] }
    }
    END {
      t = "every_byte_tx";    verdict(t, n[t] == shards && b[t] > 0 && a[t] == b[t], "rejected " a[t] " of " b[t] " (" n[t] " of " shards " shards); must be equal")
      t = "tightness_a_tx";   verdict(t, n[t] == shards && b[t] == 100000 && a[t] >= 318 && a[t] <= 476, "successes " a[t] " of " b[t] " attempts (" n[t] " of " shards " shards); band 318..=476 of 100000")
      t = "factor_q_b_tx";    verdict(t, n[t] == shards && b[t] == 5000 && a[t] >= 241 && a[t] <= 376, "trials with a success " a[t] " of " b[t] " (" n[t] " of " shards " shards); band 241..=376 of 5000")
      t = "controls_tx";      verdict(t, n[t] == shards && b[t] == 3000 && a[t] == b[t], "passed " a[t] " of " b[t] " (" n[t] " of " shards " shards); must be equal, 3000")
      exit bad
    }' > "$dir/bands.txt" || code=$?
  cat "$dir/bands.txt"
  return $code
}

if [ "${1:-}" = "--sum" ]; then
  sum_bands "${2:?results dir}" "${3:?shard count}"
  exit $?
fi

dry=""
if [ "${1:-}" = "--dry-run" ] || [ -n "${DRY_RUN:-}" ]; then dry=1; fi
SHARDS="${SHARDS:-$(nproc)}"
JOBS="${JOBS:-$SHARDS}"
export SHARDS dry

: "${GIT_COMMIT:=${dry:+dry-run}}"
: "${GIT_COMMIT:?GIT_COMMIT must be set to the commit being measured}"
if [ -z "$dry" ] && head="$(git rev-parse HEAD 2>/dev/null)"; then
  case "$head" in
    "$GIT_COMMIT"*) ;;
    *) echo "GIT_COMMIT=$GIT_COMMIT does not match the checked-out commit $head" >&2; exit 1 ;;
  esac
fi
out="results/$GIT_COMMIT-d3b-shards"
if [ -n "$dry" ]; then out="$(mktemp -d)"; trap 'rm -rf "$out"' EXIT; fi
if [ -n "$(ls -A "$out" 2>/dev/null)" ]; then
  echo "$out already exists and is not empty; refusing to overwrite earlier results" >&2
  exit 1
fi
mkdir -p "$out/shards"
export out

ts() { date -u +%Y-%m-%dT%H:%M:%SZ; }
{ rustc -Vv; cargo -V; } > "$out/toolchain.txt" 2>&1
echo "$(ts) start build" >> "$out/steps.txt"
code=0
if [ -n "$dry" ]; then echo "+ cargo test --release --locked --no-run"; else cargo test --release --locked --no-run > "$out/build-output.txt" 2>&1 || code=$?; fi
echo "$code" > "$out/build-exit-code.txt"
echo "$(ts) end   build" >> "$out/steps.txt"
if [ "$code" -ne 0 ]; then echo "the tests did not build (exit $code)" >&2; exit 1; fi

# job <name> <test file> <test> <shard index>: one process; output to shards/<name>-<index>.out, exit code to .exit.
# The unsharded tests ignore SHARD_INDEX and SHARD_COUNT and run once (index 0).
job() {
  local name="$1" file="$2" test="$3" idx="$4"
  local cmd=(cargo test --release --locked --test "$file" "$test" -- --ignored --exact --nocapture --test-threads=1)
  if [ -n "$dry" ]; then echo "+ SHARD_INDEX=$idx SHARD_COUNT=$SHARDS ${cmd[*]}"; return; fi
  SHARD_INDEX=$idx SHARD_COUNT=$SHARDS "${cmd[@]}" > "$out/shards/$name-$idx.out" 2>&1
  echo $? > "$out/shards/$name-$idx.exit"
}
export -f job

# The longest first: tightness_a_tx is about 25 CPU hours in all.
list=""
for t in "tx_forge tightness_a_tx" "tx_forge factor_q_b_tx" "tx_forge controls_tx" "tx_tamper every_byte_tx"; do
  for ((i = 0; i < SHARDS; i++)); do list+="${t#* } $t $i"$'\n'; done
done
# Not sharded, once each: D3a's every_byte and structure_tx_success (the other lab tests run in lab-d3b.sh).
for t in "tamper every_byte" "tx_forge structure_tx_success"; do
  list+="${t#* } $t 0"$'\n'
done
echo "$(ts) start shards" >> "$out/steps.txt"
printf '%s' "$list" | xargs -P "$JOBS" -L1 bash -c 'job "$@"' _
echo "$(ts) end   shards" >> "$out/steps.txt"

if [ -n "$dry" ]; then echo "+ sum the SHARD lines per test and check the bands"; exit 0; fi
rc=0
for f in "$out"/shards/*.exit; do
  [ "$(cat "$f")" -eq 0 ] || { echo "nonzero exit code $(cat "$f"): $f" | tee -a "$out/nonzero-exits.txt"; rc=1; }
done
sum_bands "$out" "$SHARDS" || rc=1
exit $rc
