#!/bin/bash
f="$1"; hits=0
for mode in -nwF -nF; do
  echo "## pass: grep $mode"
  for w in axiom sorry admit native_decide ofReduceBool implemented_by extern unsafe macro macro_rules syntax elab elab_rules notation infix infixl infixr prefix postfix initialize builtin_initialize run_cmd run_elab run_meta '#eval' export debug; do
    out=$(grep $mode -- "$w" "$f"); rc=$?
    echo "\$ grep $mode -- '$w' $f  [grep exit $rc]"
    if [ $rc -eq 0 ]; then echo "$out"; hits=$((hits+1)); fi
  done
done
echo "TOTAL HITS (word/pass pairs with a match): $hits"
[ $hits -eq 0 ]
