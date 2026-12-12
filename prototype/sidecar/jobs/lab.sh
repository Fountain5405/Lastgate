#!/usr/bin/env bash
# Lab run: tests (including the proving ones), the search, one timing run per target, one non-hiding multi-stark reading, the tamper run.
# The build is single-threaded (no `parallel` feature), so there is no thread setting.
# Usage: GIT_COMMIT=<commit> jobs/lab.sh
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

step="tests (all, including ignored)"
echo "== step: $step"
cargo test --release --locked -- --include-ignored --test-threads=1 2>&1 | tee "$out/test-output.txt"

step="build"
echo "== step: $step"
cargo build --release --locked --bins

step="search"
echo "== step: $step"
target/release/measure search --out "$out/search.json"

for i in 0 1 2; do
  step="time, target $i"
  echo "== step: $step"
  code=0
  /usr/bin/time -v -o "$out/time-v-$i.txt" \
    target/release/measure time --in "$out/search.json" --target "$i" --runs 5 --out "$out/time-$i.json" || code=$?
  echo "$code" > "$out/time-$i-exit-code.txt"
  # 3 means the search found no proof for this target: record it and go on; any other code stops the run
  if [ "$code" -eq 3 ]; then
    echo "target $i: no proof to time (exit code 3); continuing" >&2
  elif [ "$code" -ne 0 ]; then
    echo "FAILED step: $step (exit code $code)" >&2
    trap - ERR
    exit "$code"
  fi
done

step="multi-stark reading (not zero-knowledge; optional, does not stop the run)"
echo "== step: $step"
code=0
target/release/multistark_reading --out "$out/multistark.json" || code=$?
echo "$code" > "$out/multistark-exit-code.txt"
[ "$code" -eq 0 ] || echo "multistark_reading failed (exit code $code); continuing" >&2

step="tamper"
echo "== step: $step"
code=0
target/release/measure tamper --in "$out/search.json" --out "$out/tamper.json" || code=$?
echo "$code" > "$out/tamper-exit-code.txt"
echo "tamper exit code: $code (1 means an altered proof was accepted)"
# 0 and 1 are results; anything else is a failure of the run itself
if [ "$code" -gt 1 ]; then
  echo "FAILED step: $step (exit code $code)" >&2
  trap - ERR
  exit "$code"
fi
