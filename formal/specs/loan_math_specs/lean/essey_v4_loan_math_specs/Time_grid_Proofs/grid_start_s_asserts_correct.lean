-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Time_grid
import Proofs.TimeGrid

-- sui-lean:obligation-fingerprint v1 name=grid_start_s_asserts_correct sha256=85f4a926852855033ef61684540494886340cacba52996b04b817e6de3e2cd07
namespace essey_v4_loan_math_specs.Time_grid_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem grid_start_s_asserts_correct (clock : _root_.Clock.Clock) : essey_v4_loan_math_specs.Time_grid.grid_start_s_asserts_correct clock :=
  by
  unfold essey_v4_loan_math_specs.Time_grid.grid_start_s_asserts_correct
  simp [(Proofs.TimeGrid.grid_start_s_value clock).1]

end essey_v4_loan_math_specs.Time_grid_Proofs
export essey_v4_loan_math_specs.Time_grid_Proofs (grid_start_s_asserts_correct)

