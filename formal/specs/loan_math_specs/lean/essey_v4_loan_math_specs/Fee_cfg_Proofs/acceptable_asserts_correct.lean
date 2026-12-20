-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Fee_cfg
import Proofs.FeeCfg

-- sui-lean:obligation-fingerprint v1 name=acceptable_asserts_correct sha256=ca0be44626a32facced2074ec8aa0351aa858305adf6a11e0055719b81eae758
namespace essey_v4_loan_math_specs.Fee_cfg_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem acceptable_asserts_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (claimed : BoundedNat (2^256)) (clock : _root_.Clock.Clock) : essey_v4_loan_math_specs.Fee_cfg.acceptable_asserts_correct t_tv0 cfg claimed clock :=
  by
  unfold essey_v4_loan_math_specs.Fee_cfg.acceptable_asserts_correct
  simp [Proofs.FeeCfg.acceptable_no_abort]

end essey_v4_loan_math_specs.Fee_cfg_Proofs
export essey_v4_loan_math_specs.Fee_cfg_Proofs (acceptable_asserts_correct)

