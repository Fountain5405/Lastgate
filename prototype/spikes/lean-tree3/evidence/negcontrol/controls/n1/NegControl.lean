import Lean
/-!
NEGATIVE CONTROL, deliberately wrong. Not a result. Contains a theorem of type `False`
whose proof term is `True.intro` (wrong type). It is added with `debug.skipKernelTC`
(Lean/Environment.lean:77, honoured in Lean/AddDecl.lean:27-38 and :186 `addDeclAux`),
so the kernel does not check it at build time.
-/
open Lean Elab Command

set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
    { name := `NegControl.badFalse, levelParams := [],
      type := mkConst ``False, value := mkConst ``True.intro })
