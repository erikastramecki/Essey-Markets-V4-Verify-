import Lake
open Lake DSL

package fp_stem_n where

@[default_target]
lean_lib SourceProofs where
  srcDir := "Proofs"
  roots := #[`Pkg.Math_Proofs._n, `Pkg.Math_Proofs._]
