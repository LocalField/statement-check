import Mathlib

/-! # Which namespaces count as the project's own

Definitions in these namespaces are unfolded before statements are compared, and theorems in them may be used to build
countermodels. -/

open Lean Elab Command

namespace StatementCheck

initialize projectExt : EnvExtension (Array Name) ← registerEnvExtension (pure #[]) (asyncMode := .local)

/-- `#statement_project Foo Bar` makes `Foo` and `Bar` the project namespaces for the rest of the file. -/
elab "#statement_project " ns:ident+ : command =>
  modifyEnv fun env => projectExt.setState env (ns.map (·.getId))

end StatementCheck
