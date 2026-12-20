-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Floor_math
import Proofs.FloorMath

-- sui-lean:obligation-fingerprint v1 name=hb_gap_s_asserts_correct sha256=91996c2fcbd4fc4d86d51f8650522f3e13adab2924e2d7dab9b657c1fcfd8756
namespace essey_v4_loan_math_specs.Floor_math_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem hb_gap_s_asserts_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) : essey_v4_loan_math_specs.Floor_math.hb_gap_s_asserts_correct t_tv0 t_tv1 m :=
  by
  unfold essey_v4_loan_math_specs.Floor_math.hb_gap_s_asserts_correct
  simp [Proofs.FloorMath.hb_gap_s_no_abort]

end essey_v4_loan_math_specs.Floor_math_Proofs
export essey_v4_loan_math_specs.Floor_math_Proofs (hb_gap_s_asserts_correct)

