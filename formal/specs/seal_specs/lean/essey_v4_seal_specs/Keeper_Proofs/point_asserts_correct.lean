-- sui-lean:proof-source v1
import essey_v4_seal_specs.Keeper
import Proofs.KeeperPoint

-- sui-lean:obligation-fingerprint v1 name=point_asserts_correct sha256=f00e9a8e0353e569a7b6639c9ccb1820ffa6ea38e540a1e241ac1a7b83914e8e
namespace essey_v4_seal_specs.Keeper_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem point_asserts_correct : essey_v4_seal_specs.Keeper.point_asserts_correct :=
  by
    unfold essey_v4_seal_specs.Keeper.point_asserts_correct _root_.essey_v4.Keeper_key.point.aborts
    simp [_root_.Proofs.KeeperPoint.is_set_true]

end essey_v4_seal_specs.Keeper_Proofs
export essey_v4_seal_specs.Keeper_Proofs (point_asserts_correct)

