/-
Prints the names of the declarations of this development, one per line.  `check.sh` passes them
to `leanexport`, which writes them out together with everything they depend on.

  lake env lean Decls.lean
-/
import K63

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    if (`K63).isPrefixOf n && !n.isInternal then acc.push n else acc
  for n in names.qsort Name.lt do
    IO.println n
