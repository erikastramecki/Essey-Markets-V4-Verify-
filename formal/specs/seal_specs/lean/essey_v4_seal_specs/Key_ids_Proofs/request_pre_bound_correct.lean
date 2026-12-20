-- sui-lean:proof-source v1
import essey_v4_seal_specs.Key_ids
import Proofs.KeyIds

-- sui-lean:obligation-fingerprint v1 name=request_pre_bound_correct sha256=3d96ffa372792e05720231af0dc647845f375abd0b555c69f1e3211500af72a7
namespace essey_v4_seal_specs.Key_ids_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem request_pre_bound_correct (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (leaf2 : BoundedNat (2^256)) (market2 : _root_.Object.ID) : essey_v4_seal_specs.Key_ids.request_pre_bound_correct leaf market leaf2 market2 :=
  by
    unfold essey_v4_seal_specs.Key_ids.request_pre_bound_correct essey_v4_seal_specs.Key_ids.request_pre_bound_spec.requires
      essey_v4_seal_specs.Key_ids.request_pre_bound_spec.ensures
    intro hreq
    have heq : essey_v4_seal_specs.Key_ids.request_pre leaf market = essey_v4_seal_specs.Key_ids.request_pre leaf2 market2 := by simpa using hreq
    obtain ⟨h1, h2⟩ := _root_.Proofs.KeyIds.request_pre_inj _ _ _ _ heq
    subst h1 h2
    simp [BoundedNat.eq]

end essey_v4_seal_specs.Key_ids_Proofs
export essey_v4_seal_specs.Key_ids_Proofs (request_pre_bound_correct)

