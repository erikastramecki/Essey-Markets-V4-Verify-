import Lake
open Lake DSL

package fp_missing where

@[default_target]
lean_lib SourceProofs where
  srcDir := "Proofs"
  roots := #[`Pkg.Math_Proofs.missing_correct]
