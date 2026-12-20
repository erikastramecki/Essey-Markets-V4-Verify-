-- sui-lean:proof-source v1
import essey_v4_seal_specs.Keeper
import Proofs.KeeperPoint

-- sui-lean:obligation-fingerprint v1 name=point_correct sha256=688f522024ac2897ea7424f26092080cc1005f7f2abde5f8f071bbf14b7d6536
namespace essey_v4_seal_specs.Keeper_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem point_correct : essey_v4_seal_specs.Keeper.point_correct :=
  by
    have hx : BoundedNat.eq _root_.essey_v4.Keeper_key.large_uint_u256_3115195194581566608546051051654435620638611577651266936392135122833281923383 essey_v4_seal_specs.Keeper.large_uint_u256_3115195194581566608546051051654435620638611577651266936392135122833281923383 = true :=
      (bn_eq_iff _ _).mpr (by rw [_root_.essey_v4.Keeper_key.large_uint_u256_3115195194581566608546051051654435620638611577651266936392135122833281923383_val, essey_v4_seal_specs.Keeper.large_uint_u256_3115195194581566608546051051654435620638611577651266936392135122833281923383_val])
    have hy : BoundedNat.eq _root_.essey_v4.Keeper_key.large_uint_u256_18916649078241821902995120848256834946114800886901507603478391788132963576857 essey_v4_seal_specs.Keeper.large_uint_u256_18916649078241821902995120848256834946114800886901507603478391788132963576857 = true :=
      (bn_eq_iff _ _).mpr (by rw [_root_.essey_v4.Keeper_key.large_uint_u256_18916649078241821902995120848256834946114800886901507603478391788132963576857_val, essey_v4_seal_specs.Keeper.large_uint_u256_18916649078241821902995120848256834946114800886901507603478391788132963576857_val])
    unfold essey_v4_seal_specs.Keeper.point_correct essey_v4_seal_specs.Keeper.point_spec.ensures
    rw [_root_.Proofs.KeeperPoint.point_eq]
    simp only [hx, hy, Bool.and_self]

end essey_v4_seal_specs.Keeper_Proofs
export essey_v4_seal_specs.Keeper_Proofs (point_correct)

