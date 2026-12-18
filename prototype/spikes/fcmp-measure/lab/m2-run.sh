#!/bin/bash
# musings fcmp-hash-measure M2: row counts, monero-oxide 676a83a1cdcc + throwaway measurement patch, on machine-b.
J=~/musings-jobs/fcmp-hash-measure; cd $J/monero-oxide || exit 9
export PATH=$HOME/.cargo/bin:$PATH RUSTUP_TOOLCHAIN=1.99.1 CARGO_BUILD_JOBS=12 CARGO_NET_OFFLINE=true
git apply --check ../fcmps-measure.patch 2>/dev/null || patch -p1 --dry-run < ../fcmps-measure.patch >/dev/null || exit 8
[ -f .patched ] || { patch -p1 < ../fcmps-measure.patch > ../m2-patch.log && touch .patched; }
OUT=$J/out-m2; mkdir -p $OUT
nice -n 10 /usr/bin/time -v -o $OUT/time-v.txt cargo test --release --locked --offline -p full-chain-membership-proofs measure_rows -- --nocapture --test-threads=1 > $OUT/stdout.txt 2> $OUT/stderr.txt
echo $? > $OUT/exit-code.txt
