-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Fee_cfg
import Proofs.FeeCfg

-- sui-lean:obligation-fingerprint v1 name=acceptable_correct sha256=46e5988e2b0af1da86a833a36ee2b917d176790e141b3e6ae487222caf4254e3
namespace essey_v4_loan_math_specs.Fee_cfg_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem acceptable_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (claimed : BoundedNat (2^256)) (clock : _root_.Clock.Clock) : essey_v4_loan_math_specs.Fee_cfg.acceptable_correct t_tv0 cfg claimed clock :=
  by
  unfold essey_v4_loan_math_specs.Fee_cfg.acceptable_correct
  have v0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  simp [essey_v4_loan_math_specs.Fee_cfg.acceptable_spec.ensures, essey_v3_config.Fee_config.acceptable,
    essey_v3_config.Fee_config.prev_for_testing, essey_v3_config.Fee_config.commit, _root_.Clock.timestamp_ms, v0, Proofs.NatBool.beq_eq_decide]

end essey_v4_loan_math_specs.Fee_cfg_Proofs
export essey_v4_loan_math_specs.Fee_cfg_Proofs (acceptable_correct)

