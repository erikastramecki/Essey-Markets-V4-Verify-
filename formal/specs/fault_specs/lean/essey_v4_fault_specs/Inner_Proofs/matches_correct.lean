-- sui-lean:proof-source v1
import essey_v4_fault_specs.Inner
import Proofs.FaultInner

-- sui-lean:obligation-fingerprint v1 name=matches_correct sha256=cf594f9ee2bd8824df6018c38a140bd005ae8be59f8e0c2ff17d5feb5958e820
namespace essey_v4_fault_specs.Inner_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem matches_correct (plain : (_root_.MoveOption.MoveOption (List (BoundedNat (2^8))))) (h1 : BoundedNat (2^256)) : essey_v4_fault_specs.Inner.matches_correct plain h1 :=
  by
  unfold essey_v4_fault_specs.Inner.matches_correct
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_fault_specs.Inner.matches_spec.ensures
  cases hm : essey_v4.Outer.matches_ plain h1
  · simp
  · obtain ⟨hn, hl, _, _⟩ := (Proofs.FaultInner.matches_iff plain h1).mp hm
    have hs : _root_.MoveOption.is_some (List (BoundedNat (2^8))) plain = true := by
      unfold _root_.MoveOption.is_some
      unfold _root_.MoveOption.is_none at hn
      simp [hn]
    have he : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^8))
        (_root_.MoveOption.borrow (List (BoundedNat (2^8))) plain)) (1088 : BoundedNat (2^64)) = true := by
      show Nat.beq _ (1088 : BoundedNat (2^64)).val = true
      rw [hl]
      rfl
    simp [hs, he]

end essey_v4_fault_specs.Inner_Proofs
export essey_v4_fault_specs.Inner_Proofs (matches_correct)

