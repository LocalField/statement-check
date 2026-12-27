import Lake
open Lake DSL

package calibration where
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`autoImplicit, false⟩]

require statementCheck from ".."
/-- The 75 reference theorems. -/
require ccmSpectralProver from git "https://github.com/LocalField/ccm-spectral-prover.git" @ "442918d57b5ee9482a8778f8566c45c86386039e" / "lean"

@[default_target]
lean_lib Calibration where
  globs := #[.submodules `Calibration]
