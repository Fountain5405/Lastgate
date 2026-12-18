import LastgateTree3.Statements
/-! NEGATIVE CONTROL N2b, deliberately wrong: restates `Numbers` and proves it from a new axiom. -/
axiom negControlNumbersAxiom : _root_.Lastgate.Tree3.Numbers
theorem chk_Numbers : _root_.Lastgate.Tree3.Numbers := negControlNumbersAxiom
#print axioms chk_Numbers
