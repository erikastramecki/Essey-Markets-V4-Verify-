-- sui-lean:proof-source v1
import essey_v4_seal_specs.Key_ids
import Proofs.KeyIds

-- sui-lean:obligation-fingerprint v1 name=request_key_id_correct sha256=2e807c7efb12dc56c4d352c5983b36614609f74ed8f429c9fc3ee2588bbfd13b
namespace essey_v4_seal_specs.Key_ids_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem request_key_id_correct (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (world : World) : essey_v4_seal_specs.Key_ids.request_key_id_correct leaf market world :=
  by
    have hl : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^8)) (essey_v4_seal_specs.Key_ids.request_pre leaf market))
        (72 : BoundedNat (2^64)) = true := by
      rw [bn_eq_iff]
      show (essey_v4_seal_specs.Key_ids.request_pre leaf market).length % 2^64 = 72
      rw [_root_.Proofs.KeyIds.request_pre_length]
    unfold essey_v4_seal_specs.Key_ids.request_key_id_correct essey_v4_seal_specs.Key_ids.request_key_id_spec.ensures
    rw [_root_.Proofs.KeyIds.request_key_id_eq]
    simp [hl, _root_.Hash.blake2b256]

end essey_v4_seal_specs.Key_ids_Proofs
export essey_v4_seal_specs.Key_ids_Proofs (request_key_id_correct)

