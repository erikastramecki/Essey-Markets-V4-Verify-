-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v2_key_servers_correct sha256=ff0164bc001cf4d2d469dfde13a9e980f9ec66a9d522bc52b1afafc30a8c4415
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v2_key_servers_correct : essey_v4_seal_specs.Seal_set.v2_key_servers_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v2_key_servers_correct essey_v4_seal_specs.Seal_set.v2_key_servers_spec.ensures
    exact propext ⟨fun _ => rfl, fun _ => by decide⟩

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v2_key_servers_correct)

