#!/usr/bin/env bash
# After the patch, in the patched worktree: tests, KATs, d = 3 identity, degree-7 checks, sizes, smoke timing.
set -u
J=$HOME/musings-jobs/smallwood-degree7
L=$J/logs/machine-b
mkdir -p "$L"
export PATH=$HOME/.cargo/bin:$PATH
cd "$J/patched/prototype/smallwood"
step() { local name=$1; shift; echo "+ $*" >> "$L/commands.txt"; /usr/bin/time -v -o "$L/$name.time" "$@" > "$L/$name.log" 2>&1; echo "$name exit=$?" >> "$L/exit-codes.txt"; }
: > "$L/commands.txt"; : > "$L/exit-codes.txt"
echo "# cwd: $PWD (d67f6f4 + degree7.patch); every command under: systemd-run --user --scope -p MemoryMax=8G nice -n 10" >> "$L/commands.txt"
git -C "$J/patched" diff --stat > "$L/patch-stat.txt"
(rustc -vV; cargo -V) > "$L/rustc-version.txt"
step build cargo build --release --locked --offline --tests --bins
step test cargo test --release --locked --offline
step test-ignored cargo test --release --locked --offline -- --ignored
step kat-py bash -c 'python3 -I tools/kat.py > '"$L"'/kat-py.out && diff '"$L"'/kat-py.out tests/kat.txt'
cp "$J/zz_d3_identity.rs" tests/
step identity cargo test --release --locked --offline --test zz_d3_identity -- --nocapture
rm tests/zz_d3_identity.rs
grep IDENT "$L/identity.log" > "$L/identity.txt"
step identity-diff diff "$J/logs/baseline/identity.txt" "$L/identity.txt"
step checks cargo test --release --locked --offline --test degree7 -- --nocapture --test-threads 1
for d in 3 7; do for ln in 12 16; do
  step "size-d$d-N$((1<<ln))" bash -c "target/release/measure synth --lambda 128 --log-n $ln --d $d --k 4096 --proofs 20 --seed 11 > $L/size-d$d-N$((1<<ln)).json"
done; done
step model python3 -I "$J/model_vs_measured.py" "$J/patched/prototype/spikes/count-383" "$L"/size-d3-N4096.json "$L"/size-d3-N65536.json "$L"/size-d7-N4096.json "$L"/size-d7-N65536.json
for d in 3 7; do for ln in 12 16; do
  step "smoke-d$d-N$((1<<ln))" bash -c "target/release/measure synth --lambda 128 --log-n $ln --d $d --k 4096 --proofs 3 --seed 21 > $L/smoke-d$d-N$((1<<ln)).json"
done; done
step smoke-summary python3 -I "$J/kit/summarize.py" "$L"/smoke-d3-N4096.json "$L"/smoke-d3-N65536.json "$L"/smoke-d7-N4096.json "$L"/smoke-d7-N65536.json
echo DONE >> "$L/exit-codes.txt"
