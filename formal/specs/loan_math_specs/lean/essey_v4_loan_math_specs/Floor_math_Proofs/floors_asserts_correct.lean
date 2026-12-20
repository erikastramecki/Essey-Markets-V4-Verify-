-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Floor_math
import Proofs.FloorMath

-- sui-lean:obligation-fingerprint v1 name=floors_asserts_correct sha256=3e9f505ff40e234acd36d8a8e8a8dc89ed20921102655d61cd02f99f94063b6a
namespace essey_v4_loan_math_specs.Floor_math_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem floors_asserts_correct (r : _root_.essey_v3_market.Price.Reading) : essey_v4_loan_math_specs.Floor_math.floors_asserts_correct r :=
  by
  unfold essey_v4_loan_math_specs.Floor_math.floors_asserts_correct
  simp [Proofs.FloorMath.floors_no_abort]

end essey_v4_loan_math_specs.Floor_math_Proofs
export essey_v4_loan_math_specs.Floor_math_Proofs (floors_asserts_correct)

