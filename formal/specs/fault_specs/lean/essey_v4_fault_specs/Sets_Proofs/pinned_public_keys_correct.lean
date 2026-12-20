-- sui-lean:proof-source v1
import essey_v4_fault_specs.Sets
import Proofs.FaultSets

-- sui-lean:obligation-fingerprint v1 name=pinned_public_keys_correct sha256=66680cdada7580b619755feb817a39adebcfb806b58b362ee163b36abd3aa913
namespace essey_v4_fault_specs.Sets_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem pinned_public_keys_correct (set : BoundedNat (2^8)) : essey_v4_fault_specs.Sets.pinned_public_keys_correct set :=
  by
  unfold essey_v4_fault_specs.Sets.pinned_public_keys_correct
  intro _
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_fault_specs.Sets.pinned_public_keys_spec.ensures
  rw [Proofs.FaultSets.pinned_public_keys_eq, Proofs.FaultSets.set_keys_eq]
  cases h : BoundedNat.eq set (1 : BoundedNat (2^8))
  · have hn : BoundedNat.neq set (1 : BoundedNat (2^8)) = true := by
      show (!Nat.beq set.val (1 : BoundedNat (2^8)).val) = true
      have : Nat.beq set.val (1 : BoundedNat (2^8)).val = false := h
      rw [this]
      rfl
    simp only [hn, Bool.false_eq_true, if_false, if_true]
    decide
  · have hn : BoundedNat.neq set (1 : BoundedNat (2^8)) = false := by
      show (!Nat.beq set.val (1 : BoundedNat (2^8)).val) = false
      have : Nat.beq set.val (1 : BoundedNat (2^8)).val = true := h
      rw [this]
      rfl
    simp only [hn, Bool.false_eq_true, if_false, if_true]
    decide

end essey_v4_fault_specs.Sets_Proofs
export essey_v4_fault_specs.Sets_Proofs (pinned_public_keys_correct)

