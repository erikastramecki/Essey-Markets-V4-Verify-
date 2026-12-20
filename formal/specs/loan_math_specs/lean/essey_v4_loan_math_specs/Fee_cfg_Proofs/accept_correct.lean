-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Fee_cfg
import Proofs.FeeCfg

-- sui-lean:obligation-fingerprint v1 name=accept_correct sha256=d98a86896053ab2ff14c8292c86473b9393ef6b61fe012bbda063d3a4db60802
namespace essey_v4_loan_math_specs.Fee_cfg_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem accept_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (claimed : BoundedNat (2^256)) (clock : _root_.Clock.Clock) : essey_v4_loan_math_specs.Fee_cfg.accept_correct t_tv0 cfg claimed clock :=
  by
  unfold essey_v4_loan_math_specs.Fee_cfg.accept_correct essey_v4_loan_math_specs.Fee_cfg.accept_spec.asserts
  intro ha
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  simp [essey_v4_loan_math_specs.Fee_cfg.accept_spec.ensures, Proofs.FeeCfg.accept_value t_tv0 cfg claimed clock ha]

end essey_v4_loan_math_specs.Fee_cfg_Proofs
export essey_v4_loan_math_specs.Fee_cfg_Proofs (accept_correct)

