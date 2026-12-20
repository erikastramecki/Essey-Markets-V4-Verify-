-- sui-lean:proof-source v1
import essey_v4_pool_specs.Admin

-- sui-lean:obligation-fingerprint v1 name=set_mode_correct sha256=97ef72f14c378656da2c55bc8be9f580433ad481c9ffed2eaab53e324840b989

namespace essey_v4_pool_specs.Admin_Proofs

open essey_v4_pool.Pool

theorem set_mode_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (_cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (mode : BoundedNat (2^8)) : essey_v4_pool_specs.Admin.set_mode_correct t_tv0 _cap p mode := by
  unfold essey_v4_pool_specs.Admin.set_mode_correct
  intro hna
  have hno : set_mode.aborts t_tv0 _cap p mode = .NoAbort := by
    revert hna
    cases set_mode.aborts t_tv0 _cap p mode <;> simp
  have hle : BoundedNat.le mode (2 : BoundedNat (2^8)) = true := by
    cases h : BoundedNat.le mode (2 : BoundedNat (2^8))
    · exfalso
      revert hno
      unfold set_mode.aborts
      split <;> simp_all
    · rfl
  unfold essey_v4_pool_specs.Admin.set_mode_spec.ensures set_mode mode_for_spec balance_value_for_spec
    faucet_value_for_spec
  simp [hle, BoundedNat.eq]

end essey_v4_pool_specs.Admin_Proofs
export essey_v4_pool_specs.Admin_Proofs (set_mode_correct)
