-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v1_public_keys_correct sha256=0843428de8906e13305c875670f2539ff9ecb22712437f5c876abb2cf6eec615
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v1_public_keys_correct : essey_v4_seal_specs.Seal_set.v1_public_keys_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v1_public_keys_correct essey_v4_seal_specs.Seal_set.v1_public_keys_spec.ensures
    exact propext ⟨fun _ => rfl, fun _ => by decide⟩

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v1_public_keys_correct)

