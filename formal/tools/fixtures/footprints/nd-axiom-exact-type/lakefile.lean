import Lake
open Lake DSL

package fp_nd_forge where

@[default_target]
lean_lib SourceProofs where
  srcDir := "Proofs"
  roots := #[`Pkg.Math_Proofs.forge_correct]

lean_lib Trick where
  roots := #[`Trick]
