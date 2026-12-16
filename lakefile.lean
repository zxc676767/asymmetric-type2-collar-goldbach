import Lake
open Lake DSL

package «asymmetric_type2_collar_goldbach» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.15.0"

@[default_target]
lean_lib «Paper4Verification» where
  srcDir := "src"
  roots := #[`VerifyPaper4Axioms]
