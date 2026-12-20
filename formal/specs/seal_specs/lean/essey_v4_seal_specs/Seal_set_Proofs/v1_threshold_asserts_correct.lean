-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v1_threshold_asserts_correct sha256=ba95c789e88c3187cdb9a8a781dec09cb769993faaf530d385eaf50bdbf5d4fa
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v1_threshold_asserts_correct : essey_v4_seal_specs.Seal_set.v1_threshold_asserts_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v1_threshold_asserts_correct
    simp

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v1_threshold_asserts_correct)

