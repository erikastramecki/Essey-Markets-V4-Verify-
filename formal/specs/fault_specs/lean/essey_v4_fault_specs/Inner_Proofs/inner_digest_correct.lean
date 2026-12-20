-- sui-lean:proof-source v1
import essey_v4_fault_specs.Inner
import Proofs.FaultInner

-- sui-lean:obligation-fingerprint v1 name=inner_digest_correct sha256=671fc47dc66e9e21b3cc04a9b9f4165ef73963b6a6b894902e3a983272ea72f5
namespace essey_v4_fault_specs.Inner_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem inner_digest_correct (c1 : (List (BoundedNat (2^256)))) : essey_v4_fault_specs.Inner.inner_digest_correct c1 :=
  by
  unfold essey_v4_fault_specs.Inner.inner_digest_correct
  intro _
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_fault_specs.Inner.inner_digest_spec.ensures essey_v4.Outer.inner_digest
  exact nat_blt_eq_true (by rw [Proofs.FaultInner.r_val]; exact Proofs.FaultInner.poseidon_lt _)

end essey_v4_fault_specs.Inner_Proofs
export essey_v4_fault_specs.Inner_Proofs (inner_digest_correct)

