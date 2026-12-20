-- sui-lean:proof-source v1
import essey_v4_fault_specs.Sets
import Proofs.FaultSets

-- sui-lean:obligation-fingerprint v1 name=pinned_set_correct sha256=39762c26c428a9076e7e99b1068a863ada2046165ea90829568ef09610f95b70
namespace essey_v4_fault_specs.Sets_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem pinned_set_correct (e : _root_.seal_.Bf_hmac_encryption.EncryptedObject) : essey_v4_fault_specs.Sets.pinned_set_correct e :=
  by
  unfold essey_v4_fault_specs.Sets.pinned_set_correct
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_fault_specs.Sets.pinned_set_spec.ensures
  have h8 : ∀ a b : BoundedNat (2^64), a.val = b.val → BoundedNat.eq a b = true := by
    intro a b h
    show Nat.beq a.val b.val = true
    rw [h]
    exact Nat.beq_refl _
  have t8 : ∀ a b : BoundedNat (2^8), a = b → BoundedNat.eq a b = true := by
    intro a b h
    rw [h]
    exact Nat.beq_refl _
  have n01 : BoundedNat.neq (0 : BoundedNat (2^8)) 1 = true := by decide
  have n02 : BoundedNat.neq (0 : BoundedNat (2^8)) 2 = true := by decide
  have n11 : BoundedNat.neq (1 : BoundedNat (2^8)) 1 = false := by decide
  have n12 : BoundedNat.neq (1 : BoundedNat (2^8)) 2 = true := by decide
  have n21 : BoundedNat.neq (2 : BoundedNat (2^8)) 1 = true := by decide
  have n22 : BoundedNat.neq (2 : BoundedNat (2^8)) 2 = false := by decide
  have l0 : BoundedNat.le (0 : BoundedNat (2^8)) 2 = true := by decide
  have l1 : BoundedNat.le (1 : BoundedNat (2^8)) 2 = true := by decide
  have l2 : BoundedNat.le (2 : BoundedNat (2^8)) 2 = true := by decide
  rcases Proofs.FaultSets.pinned_set_cases e with h | h | h
  · simp only [h, n01, n02, l0, if_true, Bool.and_self]
  · obtain ⟨ht, hl, _⟩ := (Proofs.FaultSets.pinned_set_one e).mp h
    have hl' := h8 (_root_.MoveVector.length Address (_root_.seal_.Bf_hmac_encryption.services e)) 3 hl
    have ht' := t8 (_root_.seal_.Bf_hmac_encryption.threshold e) 2 ht
    simp only [h, n11, n12, l1, ht', hl', if_true, Bool.false_eq_true, if_false, Bool.and_self]
  · obtain ⟨ht, hl, _⟩ := (Proofs.FaultSets.pinned_set_two e).mp h
    have hl' := h8 (_root_.MoveVector.length Address (_root_.seal_.Bf_hmac_encryption.services e)) 5 hl
    have ht' := t8 (_root_.seal_.Bf_hmac_encryption.threshold e) 3 ht
    simp only [h, n21, n22, l2, ht', hl', if_true, Bool.false_eq_true, if_false, Bool.and_self]

end essey_v4_fault_specs.Sets_Proofs
export essey_v4_fault_specs.Sets_Proofs (pinned_set_correct)

