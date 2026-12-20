-- sui-lean:proof-source v1
import essey_v4_fault_specs.Inner
import Proofs.FaultInner

-- sui-lean:obligation-fingerprint v1 name=matches_asserts_correct sha256=9f27fa0d6ffdded7ac09764ef1d5572d73290681e67507153d3d815747c8c7ed
namespace essey_v4_fault_specs.Inner_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem matches_asserts_correct (plain : (_root_.MoveOption.MoveOption (List (BoundedNat (2^8))))) (h1 : BoundedNat (2^256)) : essey_v4_fault_specs.Inner.matches_asserts_correct plain h1 :=
  by
  unfold essey_v4_fault_specs.Inner.matches_asserts_correct
  rw [Proofs.FaultInner.matches_aborts]

end essey_v4_fault_specs.Inner_Proofs
export essey_v4_fault_specs.Inner_Proofs (matches_asserts_correct)

