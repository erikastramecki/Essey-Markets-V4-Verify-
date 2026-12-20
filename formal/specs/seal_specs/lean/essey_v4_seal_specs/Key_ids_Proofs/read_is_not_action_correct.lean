-- sui-lean:proof-source v1
import essey_v4_seal_specs.Key_ids
import Proofs.KeyIds

-- sui-lean:obligation-fingerprint v1 name=read_is_not_action_correct sha256=60216da2f7af361f08a4f9b13c37e98217ed4b78945e1cf15fc2fe7f7e1b71c4
namespace essey_v4_seal_specs.Key_ids_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem read_is_not_action_correct (h_dir_ab : BoundedNat (2^256)) (h_dir_ba : BoundedNat (2^256)) (now_s : BoundedNat (2^64)) (grid_start_s : BoundedNat (2^64)) (ext : BoundedNat (2^256)) (keeper_x : BoundedNat (2^256)) (keeper_y : BoundedNat (2^256)) (h1 : BoundedNat (2^256)) (fault_root : BoundedNat (2^256)) (h_dir_ab2 : BoundedNat (2^256)) (h_dir_ba2 : BoundedNat (2^256)) (now_s2 : BoundedNat (2^64)) (grid_start_s2 : BoundedNat (2^64)) (ext2 : BoundedNat (2^256)) (keeper_x2 : BoundedNat (2^256)) (keeper_y2 : BoundedNat (2^256)) (h12 : BoundedNat (2^256)) (fault_root2 : BoundedNat (2^256)) : essey_v4_seal_specs.Key_ids.read_is_not_action_correct h_dir_ab h_dir_ba now_s grid_start_s ext keeper_x keeper_y h1 fault_root h_dir_ab2 h_dir_ba2 now_s2 grid_start_s2 ext2 keeper_x2 keeper_y2 h12 fault_root2 :=
  by
    have hk : BoundedNat.neq _root_.essey_v4.Domains.dom_v4kread (0 : BoundedNat (2^256)) = true :=
      (bn_neq_iff _ _).mpr (fun hv => _root_.Proofs.KeyIds.kread_ne_zero (BoundedNat.ext hv))
    have hne := _root_.Proofs.KeyIds.read_ne_action h_dir_ab h_dir_ba now_s grid_start_s ext keeper_x keeper_y h1 fault_root
      h_dir_ab2 h_dir_ba2 now_s2 grid_start_s2 ext2 keeper_x2 keeper_y2 h12 fault_root2
    unfold essey_v4_seal_specs.Key_ids.read_is_not_action_correct essey_v4_seal_specs.Key_ids.read_is_not_action_spec.ensures
    simp [hk, bne_iff_ne, hne]

end essey_v4_seal_specs.Key_ids_Proofs
export essey_v4_seal_specs.Key_ids_Proofs (read_is_not_action_correct)

