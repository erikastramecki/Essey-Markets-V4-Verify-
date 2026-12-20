-- sui-lean:proof-source v1
import essey_v4_fault_specs.Sets
import Proofs.FaultSets

-- sui-lean:obligation-fingerprint v1 name=responder_keys_correct sha256=26e3601486a2a4ee5a42162516d61d84dfad7e1dc98b367d8651ba3c001b4ff8
namespace essey_v4_fault_specs.Sets_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem responder_keys_correct (set : BoundedNat (2^8)) (key_indices : (List (BoundedNat (2^64)))) (key_count : BoundedNat (2^64)) : essey_v4_fault_specs.Sets.responder_keys_correct set key_indices key_count :=
  by
  unfold essey_v4_fault_specs.Sets.responder_keys_correct
  intro hna
  have hno : essey_v4.Outer.responder_keys.aborts set key_indices key_count = .NoAbort := by
    revert hna
    cases essey_v4.Outer.responder_keys.aborts set key_indices key_count <;> simp
  obtain ⟨he, ht⟩ := Proofs.FaultSets.responder_keys_returns set key_indices key_count hno
  rw [Proofs.FaultSets.set_keys_eq] at ht
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_fault_specs.Sets.responder_keys_spec.ensures
  cases h : BoundedNat.eq set (1 : BoundedNat (2^8))
  · have hn : BoundedNat.neq set (1 : BoundedNat (2^8)) = true := by
      show (!Nat.beq set.val (1 : BoundedNat (2^8)).val) = true
      have : Nat.beq set.val (1 : BoundedNat (2^8)).val = false := h
      rw [this]
      rfl
    have h3 : (3 : Nat) ≤ key_count.val := by
      simp only [h, Bool.false_eq_true, if_false] at ht
      exact ht
    have hg : BoundedNat.ge key_count (3 : BoundedNat (2^64)) = true := by
      show (!Nat.blt key_count.val 3) = true
      rw [nat_blt_eq_false (by omega)]
      rfl
    simp [he, hn, hg]
  · have hn : BoundedNat.neq set (1 : BoundedNat (2^8)) = false := by
      show (!Nat.beq set.val (1 : BoundedNat (2^8)).val) = false
      have : Nat.beq set.val (1 : BoundedNat (2^8)).val = true := h
      rw [this]
      rfl
    have h2 : (2 : Nat) ≤ key_count.val := by
      simp only [h, if_true] at ht
      exact ht
    have hg : BoundedNat.ge key_count (2 : BoundedNat (2^64)) = true := by
      show (!Nat.blt key_count.val 2) = true
      rw [nat_blt_eq_false (by omega)]
      rfl
    simp [he, hn, hg]

end essey_v4_fault_specs.Sets_Proofs
export essey_v4_fault_specs.Sets_Proofs (responder_keys_correct)

