-- sui-lean:proof-source v1
import essey_v4_pool_specs.Admin
import Proofs.PoolAdmin

-- sui-lean:obligation-fingerprint v1 name=set_edge_fee_cfg_admin_frame_correct sha256=1409c79b3d0f76f5c1669acde85f0f9f18fed173a8c6235b6f9acb62c7fb06b2
namespace essey_v4_pool_specs.Admin_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem set_edge_fee_cfg_admin_frame_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (world : World) : essey_v4_pool_specs.Admin.set_edge_fee_cfg_admin_frame_correct t_tv0 cap p cfg world :=
  by
  unfold essey_v4_pool_specs.Admin.set_edge_fee_cfg_admin_frame_correct
  intro hna
  have hno : essey_v4_pool_specs.Admin.set_edge_fee_cfg_admin_frame.aborts t_tv0 cap p cfg world = .NoAbort := by
    cases hs : essey_v4_pool_specs.Admin.set_edge_fee_cfg_admin_frame.aborts t_tv0 cap p cfg world
    · rfl
    · rw [hs] at hna
      simp at hna
  unfold essey_v4_pool_specs.Admin.set_edge_fee_cfg_admin_frame.aborts at hno
  simp only [Proofs.PoolAdmin.vk_version_eq, Proofs.PoolAdmin.vk_hash_eq] at hno
  have h : essey_v4_pool.Pool.set_edge_fee_cfg.aborts t_tv0 cap p cfg world = .NoAbort := by
    cases hm : essey_v4_pool.Pool.set_edge_fee_cfg.aborts t_tv0 cap p cfg world
    · rfl
    · exfalso
      rw [hm] at hno
      simp only [] at hno
      revert hno
      repeat' split
      all_goals simp
  have hk := Proofs.PoolAdmin.set_edge_fee_cfg_vk t_tv0 cap p cfg world h
  have g := Proofs.PoolAdmin.getters_same t_tv0 p.val (essey_v4_pool.Pool.set_edge_fee_cfg t_tv0 cap p cfg
    world).1.val world (essey_v4_pool.Pool.set_edge_fee_cfg t_tv0 cap p cfg world).2 hk.1
    (Proofs.PoolAdmin.capsAt_of_capsOf hk.2 _)
  have g10 := g (10 : BoundedNat (2^8))
  have g11 := g (11 : BoundedNat (2^8))
  have g12 := g (12 : BoundedNat (2^8))
  have hfr := (Proofs.PoolAdmin.set_edge_fee_cfg_frame t_tv0 cap p cfg world h).1
  have hb : essey_v4_pool.Pool.balance_value_for_spec t_tv0 (essey_v4_pool.Pool.set_edge_fee_cfg t_tv0 cap p cfg
    world).1.val = essey_v4_pool.Pool.balance_value_for_spec t_tv0 p.val := by
    unfold essey_v4_pool.Pool.balance_value_for_spec
    rw [hfr]
  have hf : essey_v4_pool.Pool.faucet_value_for_spec t_tv0 (essey_v4_pool.Pool.set_edge_fee_cfg t_tv0 cap p cfg
    world).1.val = essey_v4_pool.Pool.faucet_value_for_spec t_tv0 p.val := by
    unfold essey_v4_pool.Pool.faucet_value_for_spec
    rw [hfr]
  have hm : essey_v4_pool.Pool.mode_for_spec t_tv0 (essey_v4_pool.Pool.set_edge_fee_cfg t_tv0 cap p cfg world).1.val
    = essey_v4_pool.Pool.mode_for_spec t_tv0 p.val := by
    unfold essey_v4_pool.Pool.mode_for_spec
    rw [hfr]
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Admin.set_edge_fee_cfg_admin_frame.ensures
  simp [Proofs.PoolAdmin.vk_version_eq, Proofs.PoolAdmin.vk_hash_eq, g10.1, g10.2, g11.1, g11.2, g12.1, g12.2, hb,
    hf, hm, BoundedNat.eq]

end essey_v4_pool_specs.Admin_Proofs
export essey_v4_pool_specs.Admin_Proofs (set_edge_fee_cfg_admin_frame_correct)

