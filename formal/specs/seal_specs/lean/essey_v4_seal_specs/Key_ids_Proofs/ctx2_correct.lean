-- sui-lean:proof-source v1
import essey_v4_seal_specs.Key_ids
import Proofs.KeyIds

-- sui-lean:obligation-fingerprint v1 name=ctx2_correct sha256=c6d634c01a5d67ff1df5aabd9ff613085b35955d08af2406890e4d0dee70deb7
namespace essey_v4_seal_specs.Key_ids_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem ctx2_correct (h_dir_ab : BoundedNat (2^256)) (h_dir_ba : BoundedNat (2^256)) (now_s : BoundedNat (2^64)) (grid_start_s : BoundedNat (2^64)) (ext : BoundedNat (2^256)) (slot : BoundedNat (2^256)) (keeper_x : BoundedNat (2^256)) (keeper_y : BoundedNat (2^256)) (h1 : BoundedNat (2^256)) (fault_root : BoundedNat (2^256)) : essey_v4_seal_specs.Key_ids.ctx2_correct h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root :=
  by
    have h6 : _root_.MoveVector.borrow (BoundedNat (2^256))
        (essey_v4_seal_specs.Key_ids.ctx2_input h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root)
        (6 : BoundedNat (2^64)) = slot := rfl
    unfold essey_v4_seal_specs.Key_ids.ctx2_correct essey_v4_seal_specs.Key_ids.ctx2_slot_spec.ensures
    intro _
    rw [_root_.Proofs.KeyIds.ctx2_eq]
    simp only [h6, bn_eq_refl, Bool.and_self]

end essey_v4_seal_specs.Key_ids_Proofs
export essey_v4_seal_specs.Key_ids_Proofs (ctx2_correct)

