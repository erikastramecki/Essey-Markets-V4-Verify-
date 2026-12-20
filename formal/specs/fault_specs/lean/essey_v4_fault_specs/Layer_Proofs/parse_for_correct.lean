-- sui-lean:proof-source v1
import essey_v4_fault_specs.Layer
import Proofs.FaultLayer

-- sui-lean:obligation-fingerprint v1 name=parse_for_correct sha256=e54ffadb8d09e9ac722369bbbfd58e11804a4716dee36fc7644ad4e9221af35f
namespace essey_v4_fault_specs.Layer_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem parse_for_correct (leaf : BoundedNat (2^256)) (bytes : (List (BoundedNat (2^8)))) (world : World) : essey_v4_fault_specs.Layer.parse_for_correct leaf bytes world :=
  by
  unfold essey_v4_fault_specs.Layer.parse_for_correct
  intro hna
  have hno : essey_v4.Outer.parse_for.aborts leaf bytes world = .NoAbort := by
    revert hna
    cases essey_v4.Outer.parse_for.aborts leaf bytes world <;> simp
  obtain ⟨hv, hp, hi, ha, hs, hl⟩ := Proofs.FaultLayer.parse_for_returns leaf bytes world hno
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_fault_specs.Layer.parse_for_spec.ensures
  have hn : BoundedNat.neq (essey_v4.Outer.pinned_set
      (_root_.seal_.Bf_hmac_encryption.parse_encrypted_object bytes)) (0 : BoundedNat (2^8)) = true := by
    show (!Nat.beq _ (0 : BoundedNat (2^8)).val) = true
    cases hb : Nat.beq (essey_v4.Outer.pinned_set
        (_root_.seal_.Bf_hmac_encryption.parse_encrypted_object bytes)).val (0 : BoundedNat (2^8)).val
    · rfl
    · exact absurd (BoundedNat.ext (Nat.eq_of_beq_eq_true hb)) hs
  have he : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^8))
      (_root_.seal_.Bf_hmac_encryption.blob (_root_.seal_.Bf_hmac_encryption.parse_encrypted_object bytes)))
      (1088 : BoundedNat (2^64)) = true := by
    show Nat.beq _ (1088 : BoundedNat (2^64)).val = true
    rw [show (_root_.MoveVector.length (BoundedNat (2^8)) (_root_.seal_.Bf_hmac_encryption.blob
      (_root_.seal_.Bf_hmac_encryption.parse_encrypted_object bytes))).val = 1088 from hl]
    rfl
  simp only [hv, Proofs.FaultLayer.keeper_key_id_world, Proofs.FaultLayer.package_id_world, hn, he]
  simp [_root_.seal_.Bf_hmac_encryption.package_id, _root_.seal_.Bf_hmac_encryption.id,
    _root_.seal_.Bf_hmac_encryption.aad, hp, hi, ha]

end essey_v4_fault_specs.Layer_Proofs
export essey_v4_fault_specs.Layer_Proofs (parse_for_correct)

