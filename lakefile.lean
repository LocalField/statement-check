import Lake
open Lake DSL

package statementCheck where
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0-rc3"

@[default_target]
lean_lib StatementCheck

/-- Worked examples; each expected verdict is checked when this is built. -/
@[default_target]
lean_lib Examples
