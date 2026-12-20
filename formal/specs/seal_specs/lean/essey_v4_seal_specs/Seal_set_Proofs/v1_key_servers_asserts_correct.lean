-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v1_key_servers_asserts_correct sha256=cb28fcdce1b5497780753c1a1ea47dd04d0adf758c69b9f74b3e31b61c7e5ab0
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v1_key_servers_asserts_correct : essey_v4_seal_specs.Seal_set.v1_key_servers_asserts_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v1_key_servers_asserts_correct
    have h : _root_.essey_v3_config.Seal_servers.key_servers.aborts = .NoAbort := rfl
    rw [h]

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v1_key_servers_asserts_correct)

