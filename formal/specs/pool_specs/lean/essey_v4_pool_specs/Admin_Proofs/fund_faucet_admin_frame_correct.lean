-- sui-lean:proof-source v1
import essey_v4_pool_specs.Admin
import Proofs.PoolAdmin

-- sui-lean:obligation-fingerprint v1 name=fund_faucet_admin_frame_correct sha256=2e576c3b195a3dbea1768e89c28a12786ea02c5c899ac054c02ee8d4fb2c7a8d
namespace essey_v4_pool_specs.Admin_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem fund_faucet_admin_frame_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (c : (_root_.Coin.Coin t_tv0)) (world : World) : essey_v4_pool_specs.Admin.fund_faucet_admin_frame_correct t_tv0 cap p c world :=
  by
  unfold essey_v4_pool_specs.Admin.fund_faucet_admin_frame_correct
  intro hna
  have hno : essey_v4_pool_specs.Admin.fund_faucet_admin_frame.aborts t_tv0 cap p c world = .NoAbort := by
    cases hs : essey_v4_pool_specs.Admin.fund_faucet_admin_frame.aborts t_tv0 cap p c world
    · rfl
    · rw [hs] at hna
      simp at hna
  unfold essey_v4_pool_specs.Admin.fund_faucet_admin_frame.aborts at hno
  simp only [Proofs.PoolAdmin.vk_version_eq, Proofs.PoolAdmin.vk_hash_eq] at hno
  have h : essey_v4_pool.Pool.fund_faucet.aborts t_tv0 cap p c world = .NoAbort := by
    cases hm : essey_v4_pool.Pool.fund_faucet.aborts t_tv0 cap p c world
    · rfl
    · exfalso
      rw [hm] at hno
      simp only [] at hno
      revert hno
      repeat' split
      all_goals simp
  have hk := Proofs.PoolAdmin.fund_faucet_vk t_tv0 cap p c world
  have g := Proofs.PoolAdmin.getters_same t_tv0 p.val (essey_v4_pool.Pool.fund_faucet t_tv0 cap p c world).1.val
    world (essey_v4_pool.Pool.fund_faucet t_tv0 cap p c world).2 hk.1
    (Proofs.PoolAdmin.capsAt_of_capsOf hk.2 _)
  have g10 := g (10 : BoundedNat (2^8))
  have g11 := g (11 : BoundedNat (2^8))
  have g12 := g (12 : BoundedNat (2^8))
  have hfr := (Proofs.PoolAdmin.fund_faucet_frame t_tv0 cap p c world).1
  have hb : essey_v4_pool.Pool.balance_value_for_spec t_tv0 (essey_v4_pool.Pool.fund_faucet t_tv0 cap p c
    world).1.val = essey_v4_pool.Pool.balance_value_for_spec t_tv0 p.val := by
    unfold essey_v4_pool.Pool.balance_value_for_spec
    rw [hfr]
  have hm : essey_v4_pool.Pool.mode_for_spec t_tv0 (essey_v4_pool.Pool.fund_faucet t_tv0 cap p c world).1.val =
    essey_v4_pool.Pool.mode_for_spec t_tv0 p.val := by
    unfold essey_v4_pool.Pool.mode_for_spec
    rw [hfr]
  have hv := Proofs.PoolAdmin.fund_faucet_value t_tv0 cap p c world h
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Admin.fund_faucet_admin_frame.ensures
  simp [Proofs.PoolAdmin.vk_version_eq, Proofs.PoolAdmin.vk_hash_eq, g10.1, g10.2, g11.1, g11.2, g12.1, g12.2, hb,
    hm, hv, BoundedNat.eq]

end essey_v4_pool_specs.Admin_Proofs
export essey_v4_pool_specs.Admin_Proofs (fund_faucet_admin_frame_correct)

