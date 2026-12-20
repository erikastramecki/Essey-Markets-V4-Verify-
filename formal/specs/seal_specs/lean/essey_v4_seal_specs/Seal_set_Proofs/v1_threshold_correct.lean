-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v1_threshold_correct sha256=a36e25d46f79e711c10f29f804f4910c431a84b3fc8eb16ba0c0482f8b81c46d
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v1_threshold_correct : essey_v4_seal_specs.Seal_set.v1_threshold_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v1_threshold_correct essey_v4_seal_specs.Seal_set.v1_threshold_spec.ensures
    exact propext ⟨fun _ => rfl, fun _ => by decide⟩

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v1_threshold_correct)

