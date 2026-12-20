-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Fee_cfg
import Proofs.FeeCfg

-- sui-lean:obligation-fingerprint v1 name=update_asserts_correct sha256=1af66770187e3819572b796621e6971bb5a903ebc6b05a9a5196d7f8ae06c3a0
namespace essey_v4_loan_math_specs.Fee_cfg_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem update_asserts_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (_cap : _root_.essey_v3_config.Fee_config.FeeAdminCap) (cfg : (Mutation ((_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)))) (new_commit : BoundedNat (2^256)) (grace_ms : BoundedNat (2^64)) (clock : _root_.Clock.Clock) (world : World) : essey_v4_loan_math_specs.Fee_cfg.update_asserts_correct t_tv0 _cap cfg new_commit grace_ms clock world :=
  by
  unfold essey_v4_loan_math_specs.Fee_cfg.update_asserts_correct
  have h := Proofs.FeeCfg.update_returns_iff t_tv0 _cap cfg new_commit grace_ms clock world
  have v0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  have hg := essey_v4_loan_math_specs.Fee_cfg.large_uint_u64_3600000_val
  have hm := essey_v4_loan_math_specs.Fee_cfg.large_uint_u64_18446744073709551615_val
  have hM := essey_v4_loan_math_specs.Fee_cfg.large_uint_u128_18446744073709551615_val
  have hc : (BoundedNat.convert (_root_.Clock.timestamp_ms clock) : BoundedNat (2^128)).val
      = clock.timestamp_ms.val := BoundedNat.convert_val_of_bound_le _ (by decide)
  have hgc : (BoundedNat.convert grace_ms : BoundedNat (2^128)).val = grace_ms.val :=
    BoundedNat.convert_val_of_bound_le _ (by decide)
  have hlt1 := clock.timestamp_ms.property
  have hlt2 := grace_ms.property
  have hsum : (BoundedNat.add (BoundedNat.convert (_root_.Clock.timestamp_ms clock) : BoundedNat (2^128))
      (BoundedNat.convert grace_ms : BoundedNat (2^128))).val = clock.timestamp_ms.val + grace_ms.val := by
    have := BoundedNat.add_val_of_no_overflow (BoundedNat.convert (_root_.Clock.timestamp_ms clock) : BoundedNat (2^128))
      (BoundedNat.convert grace_ms : BoundedNat (2^128)) (by rw [hc, hgc]; omega)
    rw [← hc, ← hgc]
    exact this
  have hA : essey_v4_loan_math_specs.Fee_cfg.update_spec.asserts t_tv0 _cap cfg new_commit grace_ms clock world = true ↔
      (new_commit.val ≠ 0 ∧ new_commit.val < _root_.essey_v3_config.Domains.r.val ∧ grace_ms.val ≤ 3600000 ∧
        clock.timestamp_ms.val + grace_ms.val < 2^64 ∧ cfg.val.version.val + 1 < 2^64) := by
    unfold essey_v4_loan_math_specs.Fee_cfg.update_spec.asserts
    generalize essey_v3_config.Fee_config.update t_tv0 _cap cfg new_commit grace_ms clock world = res
    obtain ⟨r1, r2⟩ := res
    simp [essey_v3_config.Fee_config.version, v0, hg, hm, hM, hsum, Proofs.NatBool.beq_false_iff] <;> omega
  cases ha : essey_v3_config.Fee_config.update.aborts t_tv0 _cap cfg new_commit grace_ms clock world with
  | NoAbort => simp [hA.mpr (h.mp ha)]
  | Aborted c =>
    have hn : ¬ (essey_v4_loan_math_specs.Fee_cfg.update_spec.asserts t_tv0 _cap cfg new_commit grace_ms clock world = true) := by
      intro hx
      rw [h.mpr (hA.mp hx)] at ha
      cases ha
    simp [hn]

end essey_v4_loan_math_specs.Fee_cfg_Proofs
export essey_v4_loan_math_specs.Fee_cfg_Proofs (update_asserts_correct)

