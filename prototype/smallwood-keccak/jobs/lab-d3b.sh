#!/usr/bin/env bash
# LAB ONLY (timing machine): never run this on a development machine. It runs the D3b measurements, then the ignored (heavy) tests
# that are not sharded; jobs/lab-d3b-shards.sh runs the sharded ones. Single-threaded: --test-threads=1.
# Usage: GIT_COMMIT=<commit> jobs/lab-d3b.sh [--dry-run]   (from a checkout of that commit; results go to results/$GIT_COMMIT-d3b/)
# --dry-run (or DRY_RUN=1) prints the commands it would run; it runs only rustc -Vv, cargo -V and mktemp (toolchain note, temp dir).
set -euo pipefail
cd "$(dirname "$0")/.."

dry=""
if [ "${1:-}" = "--dry-run" ] || [ -n "${DRY_RUN:-}" ]; then dry=1; fi
run() { if [ -n "$dry" ]; then echo "+ $*"; else "$@"; fi; }

: "${GIT_COMMIT:=${dry:+dry-run}}"
: "${GIT_COMMIT:?GIT_COMMIT must be set to the commit being measured}"
# When the checkout is a repository, the commit being measured must be the one checked out
# (a run from an archive has no repository and skips this).
if [ -z "$dry" ] && head="$(git rev-parse HEAD 2>/dev/null)"; then
  case "$head" in
    "$GIT_COMMIT"*) ;;
    *) echo "GIT_COMMIT=$GIT_COMMIT does not match the checked-out commit $head" >&2; exit 1 ;;
  esac
fi
out="results/$GIT_COMMIT-d3b"
if [ -n "$dry" ]; then out="$(mktemp -d)"; trap 'rm -rf "$out"' EXIT; fi
if [ -n "$(ls -A "$out" 2>/dev/null)" ]; then
  echo "$out already exists and is not empty; refusing to overwrite earlier results" >&2
  exit 1
fi
mkdir -p "$out"
export GIT_COMMIT

step=""
trap 'echo "FAILED step: $step" >&2' ERR

# measure <name> <args...>: stdout to $out/<name>.json, stderr to $out/<name>.err, exit code to $out/<name>-exit-code.txt.
# Exit code 1 is a result (a proof failed to verify or a length differed from the formula): recorded, the run goes on.
# Any other non-zero code is recorded and logged the same way: the run never stops early.
measure() {
  local name="$1"
  shift
  step="measure $name"
  echo "== step: $step"
  local code=0
  if [ -n "$dry" ]; then echo "+ target-measure/release/measure $*"; else
    target-measure/release/measure "$@" > "$out/$name.json" 2> "$out/$name.err" && code=0 || code=$?
  fi
  echo "$code" > "$out/$name-exit-code.txt"
  if [ "$code" -ne 0 ]; then
    echo "measure $name: exit code $code; continuing" >&2
  fi
}

ts() { date -u +%Y-%m-%dT%H:%M:%SZ; }
# begin <name> / end_step <name>: UTC start and end timestamps per step.
begin() { step="$1"; echo "== step: $step"; echo "$(ts) start $step" >> "$out/steps.txt"; }
end_step() { echo "$(ts) end   $1" >> "$out/steps.txt"; }

{ rustc -Vv; cargo -V; } > "$out/toolchain.txt" 2>&1

# Measurements run before the long tests, so a time-limit kill during the ignored tests cannot lose them.
begin "build the measured binary (default features)"
built=1
build_code=0
run env CARGO_TARGET_DIR=target-measure cargo build --release --locked --bin measure 2>&1 | tee "$out/build-output.txt" && build_code=0 || build_code=$?
echo "$build_code" > "$out/build-exit-code.txt"
if [ "$build_code" -ne 0 ]; then built=0; fi
end_step "build the measured binary (default features)"
if [ "$built" -eq 1 ]; then
  if [ -n "$dry" ]; then echo "+ sha256sum target-measure/release/measure"; else sha256sum target-measure/release/measure | tee "$out/measure-sha256.txt"; fi
else
  echo "the measure binary did not build; skipping the measurements, still running the tests" >&2
fi

if [ "$built" -eq 1 ]; then
begin "measurements"
measure tx-info tx-info
measure tx-size-log12-phi4-s79 tx-size --log-n 12 --phi 4 --s 79 --proofs 5
measure tx-size-log11-phi4-s72 tx-size --log-n 11 --phi 4 --s 72 --proofs 5 # R3: the N = 2048 set
for row in "1 12" "2 12" "5 8" "10 6" "20 4" "50 3" "100 2"; do
  set -- $row
  measure "plain-size-z-free-n$1-log11" plain-size --variant z-free --n "$1" --phi "$2" --log-n 11 --proofs 5
done
end_step "measurements"
fi

# The sharded tests (every_byte_tx, tightness_a_tx, factor_q_b_tx, controls_tx), D3a's every_byte and structure_tx_success
# run in jobs/lab-d3b-shards.sh.
begin "tests (all, including ignored, except the sharded ones)"
trap - ERR
{ run cargo test --release --locked --no-fail-fast -- --include-ignored --skip every_byte --skip tightness_a_tx --skip factor_q_b_tx --skip controls_tx --skip structure_tx_success --test-threads=1 --nocapture 2>&1 && echo 0 > "$out/test-exit-code.txt" || echo $? > "$out/test-exit-code.txt"; } | tee "$out/test-output.txt"
end_step "tests (all, including ignored, except the sharded ones)"

echo "== done: $out"
