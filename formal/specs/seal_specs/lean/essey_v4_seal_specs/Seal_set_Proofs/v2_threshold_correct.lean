-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v2_threshold_correct sha256=489f0f6839ae65ab034cf327f98487f40e5c12877b4f05dbba4c8eab9f1cd64b
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v2_threshold_correct : essey_v4_seal_specs.Seal_set.v2_threshold_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v2_threshold_correct essey_v4_seal_specs.Seal_set.v2_threshold_spec.ensures
    exact propext ⟨fun _ => rfl, fun _ => by decide⟩

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v2_threshold_correct)

