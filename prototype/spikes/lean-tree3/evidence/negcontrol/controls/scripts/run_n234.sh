#!/bin/bash
# run from the work dir (parent of lean/ and ctl/)
export PATH=$HOME/.elan/bin:$PATH
W=$PWD; L=$W/lean; C=$W/ctl; T=$W/n234-tmp; rm -rf $T; mkdir -p $T
echo "===== N2: axiom script ====="
run_ax() { # name, file with output
  d=$T/ax-$1; mkdir -p $d; cp "$2" $d/check.out
  ( cd $d; bash $C/axiomscript.sh ); echo "[$1: axiom script exit $?]"
}
echo "--- control: pilot's own check.out (must pass)"; cp $L/check.out $T/pilot-check.out; sha256sum $T/pilot-check.out
run_ax pilot $T/pilot-check.out
for x in a b; do
  echo "--- N2$x raw #print axioms output (script verbatim, expects fail; note total=1 not 10 so this alone proves little)"
  cat $L/NegControlN2/N2$x.out; run_ax raw-$x $L/NegControlN2/N2$x.out
  echo "--- N2$x hybrid: pilot check.out with the chk_Numbers line replaced by N2$x's #print axioms line (10 'depend' lines, script verbatim; expects fail)"
  grep "depend" $L/NegControlN2/N2$x.out > $T/line-$x
  awk -v repl="$(cat $T/line-$x)" '/^.chk_Numbers. /{print repl; next}{print}' $T/pilot-check.out > $T/hybrid-$x.out
  diff $T/pilot-check.out $T/hybrid-$x.out
  run_ax hybrid-$x $T/hybrid-$x.out
done
echo "===== N3: word scan ====="
cp $L/LastgateTree3/Proofs.lean $T/Proofs.lean
cp $T/Proofs.lean $T/Proofs-with-native_decide-comment.lean
sed -i '3a -- native_decide' $T/Proofs-with-native_decide-comment.lean
echo "--- untouched Proofs.lean: sha256 and scan (must have no hit)"; sha256sum $T/Proofs.lean
bash $C/wordscan.sh $T/Proofs.lean | grep -v "grep exit 1\]$"; echo "[untouched: exit ${PIPESTATUS[0]}]"
echo "--- diff untouched vs modified copy"; diff $T/Proofs.lean $T/Proofs-with-native_decide-comment.lean
echo "--- modified copy scan (must report the hit)"
bash $C/wordscan.sh $T/Proofs-with-native_decide-comment.lean | grep -v "grep exit 1\]$"; echo "[modified: exit ${PIPESTATUS[0]}]"
echo "===== N4: frozen-file check ====="
mkdir -p $T/n4/ok $T/n4/bad
cp $L/LastgateTree3/Statements.lean $T/n4/ok/Statements.lean
cp $L/LastgateTree3/Statements.lean $T/n4/bad/Statements.lean
sed -i '0,/Lastgate/s//Lastgatf/' $T/n4/bad/Statements.lean
echo "--- bytes differing (cmp -l | wc -l)"; cmp -l $T/n4/ok/Statements.lean $T/n4/bad/Statements.lean | wc -l
diff $T/n4/ok/Statements.lean $T/n4/bad/Statements.lean
H=b958ebae538efa5cccce07fe60b1f7a9bae36d5c57e2acae67747a12d72f8d31
for v in ok bad; do
  echo "\$ (cd $v-copy; echo '$H  Statements.lean' | sha256sum -c -)"
  ( cd $T/n4/$v; echo "$H  Statements.lean" | sha256sum -c - ); echo "[$v: exit $?]"
done
