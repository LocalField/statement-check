import Lake
open Lake DSL

package calibration where
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`autoImplicit, false⟩]

/-- The version that was calibrated here, on Lean 4.29.1. -/
require statementCheck from git "https://github.com/LocalField/statement-check.git" @ "v0.1.0"
/-- The 75 reference theorems. -/
require ccmSpectralProver from git "https://github.com/LocalField/ccm-spectral-prover.git" @ "442918d57b5ee9482a8778f8566c45c86386039e" / "lean"

@[default_target]
lean_lib Calibration where
  globs := #[.submodules `Calibration]
