-- sui-lean:proof-source v1
import essey_v4_fault_specs.Sets
import Proofs.FaultSets

-- sui-lean:obligation-fingerprint v1 name=pinned_set_asserts_correct sha256=ff741d2e48bf0f63b4e6b678258cafbd8a2331aad7f6131c8ad899bdac7d9438
namespace essey_v4_fault_specs.Sets_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem pinned_set_asserts_correct (e : _root_.seal_.Bf_hmac_encryption.EncryptedObject) : essey_v4_fault_specs.Sets.pinned_set_asserts_correct e :=
  by
  unfold essey_v4_fault_specs.Sets.pinned_set_asserts_correct
  rw [Proofs.FaultSets.pinned_set_aborts]

end essey_v4_fault_specs.Sets_Proofs
export essey_v4_fault_specs.Sets_Proofs (pinned_set_asserts_correct)

