import essey_v4.Outer
import Proofs.FaultSets

/-! The stored outer layer of `outer.move` (F3, second half): what `parse_for` checked, over the generated model. -/
namespace Proofs.FaultLayer

open essey_v4.Outer Proofs.FaultInner Proofs.FaultSets

/-- The id and the package address are computed from their inputs alone: the world passes through unchanged. -/
theorem keeper_key_id_world (leaf : BoundedNat (2^256)) (w : World) : (keeper_key_id leaf w).2 = w := rfl

theorem keeper_key_id_value (leaf : BoundedNat (2^256)) (w w' : World) :
    (keeper_key_id leaf w).1 = (keeper_key_id leaf w').1 := rfl

theorem package_id_world (w : World) : (package_id w).2 = w := rfl

theorem package_id_value (w w' : World) : (package_id w).1 = (package_id w').1 := rfl

/-- F3, stored layer. A returning `parse_for(leaf, bytes)` (`outer.move:50-56`) returns the parsed object unchanged,
and that object names this package, has the leaf's keeper key id as id and as aad, names one of the two pinned sets
and holds a blob of 1088 bytes. -/
theorem parse_for_returns (leaf : BoundedNat (2^256)) (bytes : List (BoundedNat (2^8))) (w : World)
    (h : parse_for.aborts leaf bytes w = .NoAbort) :
    parse_for leaf bytes w = (_root_.seal_.Bf_hmac_encryption.parse_encrypted_object bytes, w) ∧
    (_root_.seal_.Bf_hmac_encryption.parse_encrypted_object bytes).package_id = (package_id w).1 ∧
    (_root_.seal_.Bf_hmac_encryption.parse_encrypted_object bytes).id = (keeper_key_id leaf w).1 ∧
    (_root_.seal_.Bf_hmac_encryption.parse_encrypted_object bytes).aad =
      _root_.MoveOption.some (List (BoundedNat (2^8))) (keeper_key_id leaf w).1 ∧
    pinned_set (_root_.seal_.Bf_hmac_encryption.parse_encrypted_object bytes) ≠ (0 : BoundedNat (2^8)) ∧
    (_root_.MoveVector.length (BoundedNat (2^8))
      (_root_.seal_.Bf_hmac_encryption.parse_encrypted_object bytes).blob).val = 1088 := by
  unfold parse_for.aborts at h
  generalize he : _root_.seal_.Bf_hmac_encryption.parse_encrypted_object bytes = e at *
  have hk : keeper_key_id.aborts leaf w = .NoAbort := rfl
  split at h
  · simp only [hk, keeper_key_id_world, _root_.seal_.Bf_hmac_encryption.package_id.aborts] at h
    split at h
    · by_cases c1 : (_root_.seal_.Bf_hmac_encryption.package_id e == (package_id w).1) = true
      · simp only [c1, if_true, _root_.seal_.Bf_hmac_encryption.id.aborts,
          _root_.seal_.Bf_hmac_encryption.aad.aborts, _root_.MoveOption.some.aborts] at h
        by_cases c2 : (_root_.seal_.Bf_hmac_encryption.id e == (keeper_key_id leaf w).1) = true
        · simp only [c2, if_true] at h
          unfold parse_for.aborts.cont_0 at h
          by_cases c3 : (_root_.seal_.Bf_hmac_encryption.aad e ==
              _root_.MoveOption.some (List (BoundedNat (2^8))) (keeper_key_id leaf w).1) = true
          · simp only [c3, if_true, pinned_set_aborts, _root_.seal_.Bf_hmac_encryption.blob.aborts] at h
            by_cases c4 : BoundedNat.neq (pinned_set e) (0 : BoundedNat (2^8)) = true
            · simp only [c4, if_true, parse_for.aborts.cont_0.cont_0.cont_0] at h
              by_cases c5 : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^8))
                  (_root_.seal_.Bf_hmac_encryption.blob e)) (1088 : BoundedNat (2^64)) = true
              · refine ⟨?_, eq_of_beq c1, eq_of_beq c2, eq_of_beq c3, ?_, ?_⟩
                · unfold parse_for
                  rw [he]
                  simp only [keeper_key_id_world, package_id_world, c1, c2, c3, c4, c5, if_true]
                · intro h0
                  rw [h0] at c4
                  revert c4
                  decide
                · exact Nat.eq_of_beq_eq_true c5
              · simp [c5] at h
            · simp [c4, parse_for.aborts.cont_0.cont_0.cont_0] at h
          · simp [c3] at h
        · simp [c2, parse_for.aborts.cont_0] at h
      · simp [c1, parse_for.aborts.cont_0] at h
    · cases h
  · cases h

end Proofs.FaultLayer
