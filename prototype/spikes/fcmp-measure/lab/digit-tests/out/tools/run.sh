#!/bin/bash
# fcmp-digit-tests runner. machine-b only; writes only under its own directory.
# Usage: bash run.sh <tag> [debug-assertions]
J=$(cd "$(dirname "$0")" && pwd); TAG=${1:?tag}; DA=${2:-}
case "$J" in */musings-jobs/fcmp-digit-tests) ;; *) echo "wrong directory: $J"; exit 9;; esac
export PATH=$HOME/.cargo/bin:$PATH RUSTUP_TOOLCHAIN=1.99.1 CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=12
export CARGO_TARGET_DIR=$J/target/$TAG
[ "$DA" = "debug-assertions" ] && export CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true
OUT=$J/out-$TAG; rm -rf "$OUT"; mkdir -p "$OUT"
(cd $J/kit && sha256sum monero-oxide-676a83a1cdcc.tgz fcmps-measure-v2.patch fcmps-digit-tests.patch) > $OUT/inputs.sha256
rm -rf $J/tree-$TAG && mkdir $J/tree-$TAG || exit 9
tar -xzf $J/kit/monero-oxide-676a83a1cdcc.tgz -C $J/tree-$TAG --no-same-owner --no-same-permissions && cd $J/tree-$TAG/monero-oxide || exit 9
patch -p1 < $J/kit/fcmps-measure-v2.patch > $OUT/patch-v2.log 2>&1 || { echo patch-v2-failed > $OUT/exit-code.txt; exit 8; }
patch -p1 < $J/kit/fcmps-digit-tests.patch > $OUT/patch-digit-tests.log 2>&1 || { echo patch-digit-failed > $OUT/exit-code.txt; exit 8; }
rustc -V > $OUT/rustc-version.txt
{ echo "start $(date -u +%FT%TZ) tag=$TAG debug_assertions=${CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS:-profile-default(off)}"; rustc -Vv; cargo -V; echo "load: $(cat /proc/loadavg)"; } > $OUT/info.txt
CAP="systemd-run --user --scope -q -p MemoryMax=6G"
$CAP true 2>/dev/null || { CAP=""; ulimit -v 8000000; echo "memory cap: ulimit -v 8000000" >> $OUT/info.txt; }
[ -n "$CAP" ] && echo "memory cap: systemd-run --user --scope -p MemoryMax=6G" >> $OUT/info.txt
ARGS="test --release --locked --offline -p full-chain-membership-proofs --lib"
$CAP nice -n 10 cargo $ARGS --no-run > $OUT/build.log 2>&1; B=$?; echo $B > $OUT/build-exit-code.txt
[ $B = 0 ] || { echo build-failed > $OUT/exit-code.txt; exit 7; }
$CAP nice -n 10 cargo $ARGS tests::digit_tests -- --exact --ignored --nocapture --test-threads=1 > $OUT/test-stdout.log 2> $OUT/test-stderr.log
echo $? > $OUT/exit-code.txt
echo "end $(date -u +%FT%TZ) load: $(cat /proc/loadavg)" >> $OUT/info.txt
