import Lake
open Lake DSL

package fp_root_false where

lean_lib Pkg where
  srcDir := "Lib"
  roots := #[`Pkg.Foreign]

@[default_target]
lean_lib SourceProofs where
  srcDir := "Proofs"
  roots := #[`Pkg.Math_Proofs.root_false_correct]
