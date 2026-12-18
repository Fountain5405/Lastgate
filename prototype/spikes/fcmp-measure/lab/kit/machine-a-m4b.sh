#!/bin/bash
# fcmp-hash-measure M4b: dependent-chain field-mul bench (adds benches/mulchain.rs to crypto/helioselene).
# Usage, after machine-a-run.sh: bash machine-a-m4b.sh <same work dir>
K=$(cd "$(dirname "$0")" && pwd); W=$(cd "$1" && pwd) || exit 9; OUT=$W/out
cd $W/monero-oxide || exit 9
patch -p1 < $K/helioselene-mulchain.patch > $OUT/m4b-patch.log 2>&1; echo $? > $OUT/m4b-patch-exit-code.txt
/usr/bin/time -v -o $OUT/m4b-time-v.txt cargo bench --locked --offline -p helioselene --bench mulchain > $OUT/m4b-stdout.txt 2> $OUT/m4b-stderr.txt; echo $? > $OUT/m4b-exit-code.txt
echo "m4b end $(date -u +%FT%TZ) load: $(cat /proc/loadavg)" >> $OUT/info.txt
