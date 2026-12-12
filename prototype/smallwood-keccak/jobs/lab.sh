#!/usr/bin/env bash
# LAB ONLY: never run this on a development machine. It runs the ignored (heavy) tests and every measurement.
# Single-threaded: the crate has no thread setting; the tests run with --test-threads=1.
# Usage: GIT_COMMIT=<commit> jobs/lab.sh   (from a checkout of that commit; results go to results/$GIT_COMMIT/)
set -euo pipefail
cd "$(dirname "$0")/.."

: "${GIT_COMMIT:?GIT_COMMIT must be set to the commit being measured}"
# When the checkout is a repository, the commit being measured must be the one checked out
# (a run from an archive has no repository and skips this).
if head="$(git rev-parse HEAD 2>/dev/null)"; then
  case "$head" in
    "$GIT_COMMIT"*) ;;
    *) echo "GIT_COMMIT=$GIT_COMMIT does not match the checked-out commit $head" >&2; exit 1 ;;
  esac
fi
out="results/$GIT_COMMIT"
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
  target-measure/release/measure "$@" > "$out/$name.json" 2> "$out/$name.err" && code=0 || code=$?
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
CARGO_TARGET_DIR=target-measure cargo build --release --locked --bin measure 2>&1 | tee "$out/build-output.txt" && build_code=0 || build_code=$?
echo "$build_code" > "$out/build-exit-code.txt"
if [ "$build_code" -ne 0 ]; then built=0; fi
end_step "build the measured binary (default features)"
if [ "$built" -eq 1 ]; then
  sha256sum target-measure/release/measure | tee "$out/measure-sha256.txt"
else
  echo "the measure binary did not build; skipping info, size and sweep, still running the tests" >&2
fi

if [ "$built" -eq 1 ]; then
begin "measurements"
measure info info

# (d) sizes: every Table 1 row (n phi), both variants, 2048 leaves, 5 proofs each; z-free at 1024 and 512 leaves, 2 proofs each
for v in z-free z-committed; do
  for row in "1 12" "2 12" "5 8" "10 6" "20 4" "50 3" "100 2"; do
    set -- $row
    measure "size-$v-n$1-log11" size --variant "$v" --n "$1" --phi "$2" --log-n 11 --proofs 5
  done
done
for l in 10 9; do
  for row in "1 12" "2 12" "5 8" "10 6" "20 4" "50 3" "100 2"; do
    set -- $row
    measure "size-z-free-n$1-log$l" size --variant z-free --n "$1" --phi "$2" --log-n "$l" --proofs 2
  done
done

# (e) sweeps
for n in 1 10 100; do
  measure "sweep-z-free-n$n-log11" sweep --variant z-free --n "$n" --log-n 11
done
end_step "measurements"
fi

begin "tests (all, including ignored)"
trap - ERR
{ cargo test --release --locked --no-fail-fast -- --include-ignored --test-threads=1 --nocapture 2>&1 && echo 0 > "$out/test-exit-code.txt" || echo $? > "$out/test-exit-code.txt"; } | tee "$out/test-output.txt"
end_step "tests (all, including ignored)"

echo "== done: $out"
