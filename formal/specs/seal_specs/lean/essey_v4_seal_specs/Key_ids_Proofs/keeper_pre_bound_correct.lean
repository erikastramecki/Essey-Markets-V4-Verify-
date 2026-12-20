-- sui-lean:proof-source v1
import essey_v4_seal_specs.Key_ids
import Proofs.KeyIds

-- sui-lean:obligation-fingerprint v1 name=keeper_pre_bound_correct sha256=6245cd9f1a9f1688807995b59e2a7fc585dbae539c08ca18e17eea0dffa9dd97
namespace essey_v4_seal_specs.Key_ids_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem keeper_pre_bound_correct (leaf : BoundedNat (2^256)) (leaf2 : BoundedNat (2^256)) : essey_v4_seal_specs.Key_ids.keeper_pre_bound_correct leaf leaf2 :=
  by
    unfold essey_v4_seal_specs.Key_ids.keeper_pre_bound_correct essey_v4_seal_specs.Key_ids.keeper_pre_bound_spec.requires
      essey_v4_seal_specs.Key_ids.keeper_pre_bound_spec.ensures
    intro hreq
    have heq : essey_v4_seal_specs.Key_ids.keeper_pre leaf = essey_v4_seal_specs.Key_ids.keeper_pre leaf2 := by simpa using hreq
    have h1 := _root_.Proofs.KeyIds.keeper_pre_inj _ _ heq
    subst h1
    simp [BoundedNat.eq]

end essey_v4_seal_specs.Key_ids_Proofs
export essey_v4_seal_specs.Key_ids_Proofs (keeper_pre_bound_correct)

