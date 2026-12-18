#!/usr/bin/env bash
# usage: run.sh <workdir> [smoke]
# Unpacks Lastgate d67f6f4, applies degree7.patch, builds (--locked --offline), runs the d = 3 test
# suite (with the degree-7 checks) and the Python KATs, then the timing harness: RUNS proofs per
# (d, N), d in {3, 7}, N in {4096, 65536}, lambda 128, K = 4096. RUNS = 15 (3 in smoke mode).
# Every step's command, exit code and `time -v` go to <workdir>/logs.
set -u
KIT=$(cd "$(dirname "$0")" && pwd)
[ $# -ge 1 ] || { echo "usage: run.sh <workdir> [smoke]" >&2; exit 2; }
command -v cargo > /dev/null || export PATH=$HOME/.cargo/bin:$PATH
RUNS=15
[ "${2:-}" = smoke ] && RUNS=3
mkdir -p "$1/logs" "$1/timing"
WD=$(cd "$1" && pwd)
L=$WD/logs
: > "$L/commands.txt"; : > "$L/exit-codes.txt"
fail=0
step() {
    local name=$1; shift
    echo "+ [$name] $*" >> "$L/commands.txt"
    /usr/bin/time -v -o "$L/$name.time" "$@" > "$L/$name.log" 2>&1
    local rc=$?
    echo "$name exit=$rc" >> "$L/exit-codes.txt"
    [ $rc -eq 0 ] || fail=1
    return $rc
}
step sha256 bash -c "cd '$KIT' && sha256sum -c SHA256SUMS" || exit 1
mkdir -p "$WD/src"
step unpack tar -xf "$KIT/lastgate-d67f6f4.tar" -C "$WD/src" || exit 1
step patch bash -c "cd '$WD/src' && patch -p1 --forward < '$KIT/degree7.patch'" || exit 1
C=$WD/src/prototype/smallwood
cd "$C" || exit 1
(uname -a; rustc -vV; cargo -V) > "$L/rustc-version.txt" 2>&1
step build cargo build --release --locked --offline --tests --bins || exit 1
step test cargo test --release --locked --offline
step kat-py bash -c "python3 -I tools/kat.py > '$L/kat-py.out' && diff '$L/kat-py.out' tests/kat.txt"
for d in 3 7; do
    for ln in 12 16; do
        n=$((1 << ln))
        step "timing-d$d-N$n" bash -c "'$C/target/release/measure' synth --lambda 128 --log-n $ln --d $d --k 4096 --proofs $RUNS --seed 1 > '$WD/timing/d$d-N$n.json'"
    done
done
step summary bash -c "python3 -I '$KIT/summarize.py' '$WD'/timing/d3-N4096.json '$WD'/timing/d3-N65536.json '$WD'/timing/d7-N4096.json '$WD'/timing/d7-N65536.json"
cat "$L/summary.log"
echo "exit codes:"; cat "$L/exit-codes.txt"
exit $fail
