total=$(grep -c "depend" check.out)
good=$(grep -cE "'chk_[A-Za-z]+' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$" check.out)
test "$total" -eq 10 && test "$good" -eq 10 && ! grep -qiE "sorry|error" check.out
