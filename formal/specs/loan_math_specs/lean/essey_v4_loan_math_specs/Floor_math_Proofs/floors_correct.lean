-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Floor_math
import Proofs.FloorMath

-- sui-lean:obligation-fingerprint v1 name=floors_correct sha256=156b140a374cd83e41ac4e14586f4db1cda65dcd02305fb816261c040f2c7bef
namespace essey_v4_loan_math_specs.Floor_math_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem floors_correct (r : _root_.essey_v3_market.Price.Reading) : essey_v4_loan_math_specs.Floor_math.floors_correct r :=
  by
  unfold essey_v4_loan_math_specs.Floor_math.floors_correct
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_math_specs.Floor_math.floors_spec.ensures
  rw [Proofs.FloorMath.floors_eq]
  have hl : ∀ a b c : BoundedNat (2^64), (_root_.MoveVector.length (BoundedNat (2^64)) [a, b, c]).val = 3 :=
    fun _ _ _ => rfl
  have v3 : (3 : BoundedNat (2^64)).val = 3 := rfl
  have v0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have v1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have v2 : (2 : BoundedNat (2^64)).val = 2 := rfl
  simp [BoundedNat.eq, hl, v3, v0, v1, v2]

end essey_v4_loan_math_specs.Floor_math_Proofs
export essey_v4_loan_math_specs.Floor_math_Proofs (floors_correct)

