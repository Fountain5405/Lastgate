#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export RAYON_NUM_THREADS="${1:-24}"
[ -n "${GIT_COMMIT:-}" ] && export GIT_COMMIT
mkdir -p results
cargo test --release --locked --workspace --features record/testkit,hashfam/test-hooks -- --include-ignored --test-threads=1
cargo run --release --locked -p bench -- --depth 32 --runs 5 --out results/bench-depth32.json
cargo run --release --locked -p bench -- --depth 4 --runs 5 --out results/bench-depth4.json
