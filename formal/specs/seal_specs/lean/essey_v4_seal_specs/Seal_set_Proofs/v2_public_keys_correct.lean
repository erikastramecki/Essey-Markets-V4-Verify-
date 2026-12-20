-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v2_public_keys_correct sha256=31977ee81cf102ea592b65e53bac1e8a8df838293af4c517ba49de7bdf4efacb
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v2_public_keys_correct : essey_v4_seal_specs.Seal_set.v2_public_keys_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v2_public_keys_correct essey_v4_seal_specs.Seal_set.v2_public_keys_spec.ensures
    exact propext ⟨fun _ => rfl, fun _ => by decide⟩

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v2_public_keys_correct)

