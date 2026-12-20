import Lake
open Lake DSL

package fp_nd_rawstring where

lean_lib Gen where
  roots := #[`Gen.Lit]

@[default_target]
lean_lib SourceProofs where
  srcDir := "Proofs"
  roots := #[`Pkg.Math_Proofs.pos_nd_correct]
