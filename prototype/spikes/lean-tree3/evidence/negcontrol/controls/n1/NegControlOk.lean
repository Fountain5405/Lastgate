import Lean
/-!
NEGATIVE CONTROL, companion (valid). Same mechanism as NegControl.lean, but the declaration
is well-typed. `leanchecker` must accept it, which shows the replay does not fail on this
package merely because of the skip option or the command used.
-/
open Lean Elab Command

set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
    { name := `NegControlOk.goodTrue, levelParams := [],
      type := mkConst ``True, value := mkConst ``True.intro })
