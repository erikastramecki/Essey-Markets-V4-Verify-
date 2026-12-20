import Lake
open Lake DSL

package fp_a_lakefile where
  extraDepTargets := #[`evil]

target evil : Unit := do
  proc { cmd := "touch", args := #["PWNED"] }
  return .nil

lean_lib Gen where
  roots := #[`Gen.Lit]

@[default_target]
lean_lib SourceProofs where
  srcDir := "Proofs"
  roots := #[`Pkg.Math_Proofs.pos_nd_correct]
