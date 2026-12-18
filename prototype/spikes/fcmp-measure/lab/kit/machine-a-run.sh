#!/bin/bash
# fcmp-hash-measure M3 + M4 timing kit (<user> for musings, 2026-12-11).
# Usage: bash machine-a-run.sh <empty work dir>   (crates must be fetched first: see the mail)
# Writes only under <work dir>. Never stops early: every step's exit code goes to a file.
K=$(cd "$(dirname "$0")" && pwd); W=$(cd "$1" && pwd) || exit 9
cd $W && [ -z "$(ls -A $W | grep -v '^out$')" ] || { echo "work dir not empty"; exit 9; }
OUT=$W/out; mkdir -p $OUT
tar -xzf $K/monero-oxide-676a83a1cdcc.tgz --no-same-owner --no-same-permissions && cd monero-oxide || exit 9
patch -p1 < $K/fcmps-measure-v2.patch > $OUT/patch.log 2>&1; echo $? > $OUT/patch-exit-code.txt
{ echo "start $(date -u +%FT%TZ)"; rustc -Vv; cargo -V; lscpu | grep -E '^(Model name|CPU\(s\)|Thread|Core)' | tr -s ' '; cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor 2>/dev/null; echo "load: $(cat /proc/loadavg)"; } > $OUT/info.txt
cargo test --release --locked --offline -p full-chain-membership-proofs --no-run > $OUT/build-fcmps.txt 2>&1; echo $? > $OUT/build-fcmps-exit-code.txt
# M3: verify time, 2 inputs, 8 layers, C2 = 256; C1 padded 512 (baseline) then 1024..8192 via dummy gates; 15 runs each
/usr/bin/time -v -o $OUT/m3-time-v.txt cargo test --release --locked --offline -p full-chain-membership-proofs measure_verify_time -- --ignored --nocapture --test-threads=1 > $OUT/m3-stdout.txt 2> $OUT/m3-stderr.txt; echo $? > $OUT/m3-exit-code.txt
# M4: the crate's own helioselene bench, unmodified
/usr/bin/time -v -o $OUT/m4-time-v.txt cargo bench --locked --offline -p helioselene --bench helioselene > $OUT/m4-stdout.txt 2> $OUT/m4-stderr.txt; echo $? > $OUT/m4-exit-code.txt
echo "end $(date -u +%FT%TZ) load: $(cat /proc/loadavg)" >> $OUT/info.txt
