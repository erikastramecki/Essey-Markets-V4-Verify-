-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v2_threshold_asserts_correct sha256=8d5b3f7f165d07384dd84148372fe1cffd7417ef2df6324c91cf0698f8593a5e
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v2_threshold_asserts_correct : essey_v4_seal_specs.Seal_set.v2_threshold_asserts_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v2_threshold_asserts_correct
    simp

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v2_threshold_asserts_correct)

