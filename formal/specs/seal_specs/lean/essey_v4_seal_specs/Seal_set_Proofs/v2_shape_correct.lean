-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v2_shape_correct sha256=54a95495b32a29418c0a4115d4e78c68f4fa408cb4b4fd7c453a82625869d70e
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v2_shape_correct : essey_v4_seal_specs.Seal_set.v2_shape_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v2_shape_correct essey_v4_seal_specs.Seal_set.v2_shape_spec.ensures
    exact propext ⟨fun _ => rfl, fun _ => by decide⟩

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v2_shape_correct)

