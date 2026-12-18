#!/bin/bash
# fcmp-hash-measure wide-leaf timing kit (<user> for musings, 2026-12-14).
# Usage: bash machine-a-run.sh <empty work dir> [smoke]   (crates must already be in ~/.cargo: M3 setup)
# smoke = 3 timing runs instead of 15. Writes only under <work dir>. Never stops early:
# every step's exit code goes to a file. Run on the idle box, governor at performance (as M3).
K=$(cd "$(dirname "$0")" && pwd); W=$(cd "$1" && pwd) || exit 9
RUNS=15; [ "$2" = smoke ] && RUNS=3
cd $W && [ -z "$(ls -A $W | grep -v '^out$')" ] || { echo "work dir not empty"; exit 9; }
OUT=$W/out; mkdir -p $OUT
tar -xzf $K/monero-oxide-676a83a1cdcc.tgz --no-same-owner --no-same-permissions && cd monero-oxide || exit 9
patch -p1 < $K/fcmps-measure-v2.patch > $OUT/patch-v2.log 2>&1; echo $? > $OUT/patch-v2-exit-code.txt
patch -p1 < $K/wide-leaf.patch > $OUT/patch-wide.log 2>&1; echo $? > $OUT/patch-wide-exit-code.txt
{ echo "start $(date -u +%FT%TZ) runs=$RUNS"; rustc -Vv; cargo -V; lscpu | grep -E '^(Model name|CPU\(s\)|Thread|Core)' | tr -s ' '; cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor 2>/dev/null; echo "load: $(cat /proc/loadavg)"; echo "RUSTUP_TOOLCHAIN=$RUSTUP_TOOLCHAIN"; } > $OUT/info.txt
# baseline = feature off (as M3), then widened = feature wide-leaf
for V in base wide; do
  F=""; [ $V = wide ] && F="--features wide-leaf"
  T="cargo test --release --locked --offline -p full-chain-membership-proofs $F"
  $T --no-run > $OUT/$V-build.txt 2>&1; echo $? > $OUT/$V-build-exit-code.txt
  # row counts and proof size, layers 1..=9, 2 inputs (FCMP_ROWS lines are the circuit's own counts)
  /usr/bin/time -v -o $OUT/$V-rows-time-v.txt $T leaf_rows -- --nocapture --test-threads=1 > $OUT/$V-rows-stdout.txt 2> $OUT/$V-rows-stderr.txt; echo $? > $OUT/$V-rows-exit-code.txt
  # honest accepted (both builds); wrong rec_o rejected (wide build)
  /usr/bin/time -v -o $OUT/$V-checks-time-v.txt $T leaf_checks -- --nocapture --test-threads=1 > $OUT/$V-checks-stdout.txt 2> $OUT/$V-checks-stderr.txt; echo $? > $OUT/$V-checks-exit-code.txt
  # verify time, 2 inputs, 8 layers, C2 = 256
  FCMP_RUNS=$RUNS /usr/bin/time -v -o $OUT/$V-time-time-v.txt $T leaf_verify_time -- --ignored --nocapture --test-threads=1 > $OUT/$V-time-stdout.txt 2> $OUT/$V-time-stderr.txt; echo $? > $OUT/$V-time-exit-code.txt
done
echo "end $(date -u +%FT%TZ) load: $(cat /proc/loadavg)" >> $OUT/info.txt
