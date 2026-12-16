import LastgateTree3.Statements
import LastgateTree3.Proofs

/-!
Each theorem below restates one frozen claim from `Statements.lean` and takes its proof
from `Proofs.lean`. If a proof has any other type, this file does not build.

The check theorems have plain names in the root namespace, so no namespace, and none of its
scoped notation or instances, is open while they elaborate. Every referenced name starts
with `_root_.`, so a declaration in `Proofs.lean` whose longer name ends in the same parts
cannot be picked up instead.

Building is not enough. Lean only warns about `sorry`, and the axiom report only reports.
The lab's acceptance script checks the report below: each line must list no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.
-/

theorem chk_LevelSound : _root_.Lastgate.Tree3.LevelSound :=
  _root_.Lastgate.Tree3.Proofs.levelSound
theorem chk_LevelComplete : _root_.Lastgate.Tree3.LevelComplete :=
  _root_.Lastgate.Tree3.Proofs.levelComplete
theorem chk_IndexBound : _root_.Lastgate.Tree3.IndexBound :=
  _root_.Lastgate.Tree3.Proofs.indexBound
theorem chk_IndexInjective : _root_.Lastgate.Tree3.IndexInjective :=
  _root_.Lastgate.Tree3.Proofs.indexInjective
theorem chk_Numbers : _root_.Lastgate.Tree3.Numbers :=
  _root_.Lastgate.Tree3.Proofs.numbers
theorem chk_PathSound : _root_.Lastgate.Tree3.PathSound :=
  _root_.Lastgate.Tree3.Proofs.pathSound
theorem chk_PathComplete : _root_.Lastgate.Tree3.PathComplete :=
  _root_.Lastgate.Tree3.Proofs.pathComplete
theorem chk_Headline : _root_.Lastgate.Tree3.Headline :=
  _root_.Lastgate.Tree3.Proofs.headline
theorem chk_SanityIndex : _root_.Lastgate.Tree3.SanityIndex :=
  _root_.Lastgate.Tree3.Proofs.sanityIndex
theorem chk_SanityPlace : _root_.Lastgate.Tree3.SanityPlace :=
  _root_.Lastgate.Tree3.Proofs.sanityPlace

#print axioms chk_LevelSound
#print axioms chk_LevelComplete
#print axioms chk_IndexBound
#print axioms chk_IndexInjective
#print axioms chk_Numbers
#print axioms chk_PathSound
#print axioms chk_PathComplete
#print axioms chk_Headline
#print axioms chk_SanityIndex
#print axioms chk_SanityPlace
