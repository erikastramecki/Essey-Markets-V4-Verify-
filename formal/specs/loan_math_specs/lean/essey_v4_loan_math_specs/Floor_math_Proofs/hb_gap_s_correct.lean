-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Floor_math
import Proofs.FloorMath

-- sui-lean:obligation-fingerprint v1 name=hb_gap_s_correct sha256=7a6bf14b2e114dc7c9a41d3479100515b21155a7a99c06e7ea6a309ec4d09853
namespace essey_v4_loan_math_specs.Floor_math_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem hb_gap_s_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) : essey_v4_loan_math_specs.Floor_math.hb_gap_s_correct t_tv0 t_tv1 m :=
  by
  unfold essey_v4_loan_math_specs.Floor_math.hb_gap_s_correct
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_math_specs.Floor_math.hb_gap_s_spec.ensures
  rw [Proofs.FloorMath.hb_gap_s_value]
  rcases hO : _root_.essey_v3_market.Market.oracle_of t_tv0 t_tv1 m with ⟨o, f⟩
  simp [BoundedNat.eq]

end essey_v4_loan_math_specs.Floor_math_Proofs
export essey_v4_loan_math_specs.Floor_math_Proofs (hb_gap_s_correct)

