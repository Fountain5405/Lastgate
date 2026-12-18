#!/bin/bash
# fcmp-digit-tests-obs2-hs runner. machine-b only; writes only under its own directory.
# Usage: bash run.sh <tag> [debug-assertions]
J=$(cd "$(dirname "$0")" && pwd); TAG=${1:?tag}; DA=${2:-}
case "$J" in */musings-jobs/fcmp-digit-tests-obs2-hs) ;; *) echo "wrong directory: $J"; exit 9;; esac
export PATH=$HOME/.cargo/bin:$PATH RUSTUP_TOOLCHAIN=1.99.1 CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=12
export CARGO_TARGET_DIR=$J/target/$TAG
[ "$DA" = "debug-assertions" ] && export CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true
OUT=$J/out-$TAG; rm -rf "$OUT"; mkdir -p "$OUT"
(cd $J/kit && sha256sum monero-oxide-676a83a1cdcc.tgz fcmps-measure-v2.patch fcmps-digit-tests.patch fcmps-digit-tests-amount.patch fcmps-digit-tests-obs2.patch fcmps-digit-tests-obs2-mp.patch fcmps-digit-tests-obs2-hs.patch) > $OUT/inputs.sha256
rm -rf $J/tree-$TAG && mkdir $J/tree-$TAG || exit 9
tar -xzf $J/kit/monero-oxide-676a83a1cdcc.tgz -C $J/tree-$TAG --no-same-owner --no-same-permissions && cd $J/tree-$TAG/monero-oxide || exit 9
for P in fcmps-measure-v2 fcmps-digit-tests fcmps-digit-tests-amount fcmps-digit-tests-obs2 fcmps-digit-tests-obs2-mp fcmps-digit-tests-obs2-hs; do
  patch -p1 < $J/kit/$P.patch > $OUT/patch-$P.log 2>&1 || { echo "patch-failed $P" > $OUT/exit-code.txt; exit 8; }
done
rustc -V > $OUT/rustc-version.txt
{ echo "start $(date -u +%FT%TZ) tag=$TAG debug_assertions=${CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS:-profile-default(off)}"; rustc -Vv; cargo -V; echo "load: $(cat /proc/loadavg)"; } > $OUT/info.txt
CAP="systemd-run --user --scope -q -p MemoryMax=6G"
$CAP true 2>/dev/null || { CAP=""; ulimit -v 8000000; echo "memory cap: ulimit -v 8000000" >> $OUT/info.txt; }
[ -n "$CAP" ] && echo "memory cap: systemd-run --user --scope -p MemoryMax=6G" >> $OUT/info.txt
ARGS="test --release --locked --offline -p full-chain-membership-proofs --lib"
$CAP nice -n 10 cargo $ARGS --no-run > $OUT/build.log 2>&1; B=$?; echo $B > $OUT/build-exit-code.txt
[ $B = 0 ] || { echo build-failed > $OUT/exit-code.txt; exit 7; }
for T in hs_cases; do
  echo "$T start $(date -u +%FT%TZ)" >> $OUT/info.txt
  $CAP nice -n 10 cargo $ARGS tests::digit_obs2_$T -- --exact --ignored --nocapture --test-threads=1 > $OUT/$T-stdout.log 2> $OUT/$T-stderr.log
  echo $? > $OUT/$T-exit-code.txt
  echo "$T end $(date -u +%FT%TZ) load: $(cat /proc/loadavg)" >> $OUT/info.txt
done
echo "$(cat $OUT/hs_cases-exit-code.txt)" > $OUT/exit-code.txt
