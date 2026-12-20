import Lake
open Lake DSL

package fp_empty where

@[default_target]
lean_lib SourceProofs where
  srcDir := "Proofs"
  roots := #[`Pkg.Math_Proofs.empty_correct]
