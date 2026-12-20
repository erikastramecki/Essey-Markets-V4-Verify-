-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Fee_cfg
import Proofs.FeeCfg

-- sui-lean:obligation-fingerprint v1 name=accept_asserts_correct sha256=d10c314d43adf1f11866c4e047b5351148fbc97da2ba4feab7798283854b894f
namespace essey_v4_loan_math_specs.Fee_cfg_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem accept_asserts_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (claimed : BoundedNat (2^256)) (clock : _root_.Clock.Clock) : essey_v4_loan_math_specs.Fee_cfg.accept_asserts_correct t_tv0 cfg claimed clock :=
  by
  unfold essey_v4_loan_math_specs.Fee_cfg.accept_asserts_correct essey_v4_loan_math_specs.Fee_cfg.accept_spec.asserts
  have h := Proofs.FeeCfg.accept_returns_iff t_tv0 cfg claimed clock
  cases ha : essey_v3_config.Fee_config.accept.aborts t_tv0 cfg claimed clock with
  | NoAbort => simp [h.mp ha]
  | Aborted c =>
    cases hb : essey_v3_config.Fee_config.acceptable t_tv0 cfg claimed clock
    · simp
    · rw [h.mpr hb] at ha
      cases ha

end essey_v4_loan_math_specs.Fee_cfg_Proofs
export essey_v4_loan_math_specs.Fee_cfg_Proofs (accept_asserts_correct)

