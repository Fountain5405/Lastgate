#!/bin/bash
# musings fcmp-hash-measure M3 smoke/timing: fresh monero-oxide 676a83a1cdcc + fcmps-measure-v2.patch; ignored test measure_verify_time.
J=$(cd "$(dirname "$0")" && pwd); cd $J || exit 9
rm -rf m3tree && mkdir m3tree && tar -xzf monero-oxide-676a83a1cdcc.tgz -C m3tree --no-same-owner --no-same-permissions && cd m3tree/monero-oxide || exit 9
patch -p1 < $J/fcmps-measure-v2.patch > $J/m3-patch.log || exit 8
export PATH=$HOME/.cargo/bin:$PATH RUSTUP_TOOLCHAIN=${RUSTUP_TOOLCHAIN:-1.99.1} CARGO_NET_OFFLINE=true
OUT=$J/out-m3; mkdir -p $OUT
{ echo "start $(date -u +%FT%TZ)"; rustc -V; lscpu | grep -E '^Model name' | tr -s ' '; echo "load: $(cat /proc/loadavg)"; } > $OUT/info.txt
cargo test --release --locked --offline -p full-chain-membership-proofs --no-run > $OUT/build.txt 2>&1 || { echo build-failed > $OUT/exit-code.txt; exit 7; }
/usr/bin/time -v -o $OUT/time-v.txt cargo test --release --locked --offline -p full-chain-membership-proofs measure_verify_time -- --ignored --nocapture --test-threads=1 > $OUT/stdout.txt 2> $OUT/stderr.txt
echo $? > $OUT/exit-code.txt
echo "end $(date -u +%FT%TZ) load: $(cat /proc/loadavg)" >> $OUT/info.txt
