import Lake
open Lake DSL

package fp_a_require where

require evil from "../outside/evil"

lean_lib Gen where
  roots := #[`Gen.Lit]

@[default_target]
lean_lib SourceProofs where
  srcDir := "Proofs"
  roots := #[`Pkg.Math_Proofs.pos_nd_correct]
