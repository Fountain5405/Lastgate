#!/bin/bash
# curve383-msm timing kit (<user> for musings, 2026-12-12).
# Usage: bash machine-a-run.sh <empty work dir> [--smoke]   (no network needed: crates are vendored in the tgz)
# Writes only under <work dir>. Never stops early: every step's exit code goes to a file.
K=$(cd "$(dirname "$0")" && pwd); W=$(cd "$1" && pwd) || exit 9; SM=$2
cd $W && [ -z "$(ls -A $W | grep -v '^out$')" ] || { echo "work dir not empty"; exit 9; }
OUT=$W/out; mkdir -p $OUT
tar -xzf $K/curve383-msm-src.tgz --no-same-owner --no-same-permissions && cd curve383-msm || exit 9
{ echo "start $(date -u +%FT%TZ)"; rustc -Vv; cargo -V; lscpu | grep -E '^(Model name|CPU\(s\)|Thread|Core)' | tr -s ' '; cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor 2>/dev/null; echo "load: $(cat /proc/loadavg)"; echo "bench args: ${SM:-full}"; } > $OUT/info.txt
cargo build --release --locked --offline > $OUT/build.txt 2>&1; echo $? > $OUT/build-exit-code.txt
/usr/bin/time -v -o $OUT/params-time-v.txt ./target/release/params > $OUT/params.txt 2> $OUT/params-stderr.txt; echo $? > $OUT/params-exit-code.txt
/usr/bin/time -v -o $OUT/bench-time-v.txt ./target/release/bench $SM > $OUT/bench.txt 2> $OUT/bench-stderr.txt; echo $? > $OUT/bench-exit-code.txt
python3 -I $K/analyze.py $OUT/bench.txt > $OUT/table.md 2> $OUT/analyze-stderr.txt; echo $? > $OUT/analyze-exit-code.txt
cp Cargo.lock $OUT/; (cd $OUT && sha256sum * > SHA256SUMS)
echo "end $(date -u +%FT%TZ) load: $(cat /proc/loadavg)" >> $OUT/info.txt
