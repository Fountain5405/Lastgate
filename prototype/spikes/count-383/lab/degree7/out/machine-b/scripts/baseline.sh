#!/usr/bin/env bash
# Baseline at d67f6f4, unchanged sources (the identity dump test is copied in, untracked).
set -u
J=$HOME/musings-jobs/smallwood-degree7
L=$J/logs/baseline
mkdir -p "$L"
export PATH=$HOME/.cargo/bin:$PATH
cd "$J/src/prototype/smallwood"
step() { local name=$1; shift; echo "+ $*" >> "$L/commands.txt"; /usr/bin/time -v "$@" > "$L/$name.log" 2>&1; echo "$name exit=$?" >> "$L/exit-codes.txt"; }
: > "$L/commands.txt"; : > "$L/exit-codes.txt"
git -C "$J/src" rev-parse HEAD > "$L/commit.txt"
git -C "$J/src" status --short > "$L/git-status.txt"
rustc -vV > "$L/rustc-version.txt"; cargo -V >> "$L/rustc-version.txt"
step fetch cargo fetch --locked
step build cargo build --release --locked --tests --bins
step test cargo test --release --locked
step test-ignored cargo test --release --locked -- --ignored
step kat-py bash -c 'python3 -I tools/kat.py > '"$L"'/kat-py.out && diff '"$L"'/kat-py.out tests/kat.txt'
cp "$J/zz_d3_identity.rs" tests/
step identity cargo test --release --locked --test zz_d3_identity -- --nocapture
rm tests/zz_d3_identity.rs
grep IDENT "$L/identity.log" > "$L/identity.txt"
echo DONE >> "$L/exit-codes.txt"
