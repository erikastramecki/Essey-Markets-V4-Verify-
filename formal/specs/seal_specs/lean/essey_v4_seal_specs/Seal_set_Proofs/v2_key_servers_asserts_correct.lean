-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v2_key_servers_asserts_correct sha256=899ad7611d3c27022b6b1d2c2f53f94c3cf627f2d650ce89b7dde214ba079dc4
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v2_key_servers_asserts_correct : essey_v4_seal_specs.Seal_set.v2_key_servers_asserts_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v2_key_servers_asserts_correct
    have h : _root_.essey_v4.Seal_set_v2.key_servers.aborts = .NoAbort := rfl
    rw [h]

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v2_key_servers_asserts_correct)

