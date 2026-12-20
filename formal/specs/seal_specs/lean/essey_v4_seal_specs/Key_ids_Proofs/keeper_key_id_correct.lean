-- sui-lean:proof-source v1
import essey_v4_seal_specs.Key_ids
import Proofs.KeyIds

-- sui-lean:obligation-fingerprint v1 name=keeper_key_id_correct sha256=3eac925577a953c2e7bdba08d57eb6a046cd1591f7a5d3a515a2fefec903b216
namespace essey_v4_seal_specs.Key_ids_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem keeper_key_id_correct (leaf : BoundedNat (2^256)) (world : World) : essey_v4_seal_specs.Key_ids.keeper_key_id_correct leaf world :=
  by
    have hl : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^8)) (essey_v4_seal_specs.Key_ids.keeper_pre leaf))
        (40 : BoundedNat (2^64)) = true := by
      rw [bn_eq_iff]
      show (essey_v4_seal_specs.Key_ids.keeper_pre leaf).length % 2^64 = 40
      rw [_root_.Proofs.KeyIds.keeper_pre_length]
    unfold essey_v4_seal_specs.Key_ids.keeper_key_id_correct essey_v4_seal_specs.Key_ids.keeper_key_id_spec.ensures
    rw [_root_.Proofs.KeyIds.keeper_key_id_eq]
    simp [hl, _root_.Hash.blake2b256]

end essey_v4_seal_specs.Key_ids_Proofs
export essey_v4_seal_specs.Key_ids_Proofs (keeper_key_id_correct)

