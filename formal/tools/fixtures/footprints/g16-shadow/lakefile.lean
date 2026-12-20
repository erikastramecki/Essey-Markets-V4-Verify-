import Lake
open Lake DSL

package fp_g16_shadow where

@[default_target]
lean_lib SourceProofs where
  srcDir := "Proofs"
  roots := #[`Pkg.Math_Proofs.forge_correct, `Sui.Groth16Natives]
