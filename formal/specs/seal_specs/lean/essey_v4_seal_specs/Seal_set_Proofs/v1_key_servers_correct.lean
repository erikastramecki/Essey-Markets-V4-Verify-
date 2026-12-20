-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v1_key_servers_correct sha256=f07a42b9e3205dec46bd2d098e9fcdca7afcbda3edba0b5ccb5c2748fda1b288
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v1_key_servers_correct : essey_v4_seal_specs.Seal_set.v1_key_servers_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v1_key_servers_correct essey_v4_seal_specs.Seal_set.v1_key_servers_spec.ensures
    exact propext ⟨fun _ => rfl, fun _ => by decide⟩

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v1_key_servers_correct)

