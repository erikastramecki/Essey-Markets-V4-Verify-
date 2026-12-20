import Lake
open Lake DSL

package fp_nd_helper where

lean_lib Helper where
  srcDir := "Lib"
  roots := #[`Helper]

@[default_target]
lean_lib SourceProofs where
  srcDir := "Proofs"
  roots := #[`Pkg.Math_Proofs.forge_correct]
