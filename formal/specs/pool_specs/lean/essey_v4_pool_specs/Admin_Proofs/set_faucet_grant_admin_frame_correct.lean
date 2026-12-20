-- sui-lean:proof-source v1
import essey_v4_pool_specs.Admin
import Proofs.PoolAdmin

-- sui-lean:obligation-fingerprint v1 name=set_faucet_grant_admin_frame_correct sha256=97a16fe60e3c64cc14a4f68fb062c1ba967460127382fec200810dc590b73ee1
namespace essey_v4_pool_specs.Admin_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem set_faucet_grant_admin_frame_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (value : BoundedNat (2^64)) (world : World) : essey_v4_pool_specs.Admin.set_faucet_grant_admin_frame_correct t_tv0 cap p value world :=
  by
  unfold essey_v4_pool_specs.Admin.set_faucet_grant_admin_frame_correct
  intro hna
  have hno : essey_v4_pool_specs.Admin.set_faucet_grant_admin_frame.aborts t_tv0 cap p value world = .NoAbort := by
    cases hs : essey_v4_pool_specs.Admin.set_faucet_grant_admin_frame.aborts t_tv0 cap p value world
    · rfl
    · rw [hs] at hna
      simp at hna
  unfold essey_v4_pool_specs.Admin.set_faucet_grant_admin_frame.aborts at hno
  simp only [Proofs.PoolAdmin.vk_version_eq, Proofs.PoolAdmin.vk_hash_eq] at hno
  have h : essey_v4_pool.Pool.set_faucet_grant.aborts t_tv0 cap p value world = .NoAbort := by
    cases hm : essey_v4_pool.Pool.set_faucet_grant.aborts t_tv0 cap p value world
    · rfl
    · exfalso
      rw [hm] at hno
      simp only [] at hno
      revert hno
      repeat' split
      all_goals simp
  have hk := Proofs.PoolAdmin.set_faucet_grant_vk t_tv0 cap p value world h
  have g := Proofs.PoolAdmin.getters_same t_tv0 p.val (essey_v4_pool.Pool.set_faucet_grant t_tv0 cap p value
    world).1.val world (essey_v4_pool.Pool.set_faucet_grant t_tv0 cap p value world).2 hk.1
    (Proofs.PoolAdmin.capsAt_of_capsOf hk.2 _)
  have g10 := g (10 : BoundedNat (2^8))
  have g11 := g (11 : BoundedNat (2^8))
  have g12 := g (12 : BoundedNat (2^8))
  have hfr := (Proofs.PoolAdmin.set_faucet_grant_frame t_tv0 cap p value world h).1
  have hb : essey_v4_pool.Pool.balance_value_for_spec t_tv0 (essey_v4_pool.Pool.set_faucet_grant t_tv0 cap p value
    world).1.val = essey_v4_pool.Pool.balance_value_for_spec t_tv0 p.val := by
    unfold essey_v4_pool.Pool.balance_value_for_spec
    rw [hfr]
  have hf : essey_v4_pool.Pool.faucet_value_for_spec t_tv0 (essey_v4_pool.Pool.set_faucet_grant t_tv0 cap p value
    world).1.val = essey_v4_pool.Pool.faucet_value_for_spec t_tv0 p.val := by
    unfold essey_v4_pool.Pool.faucet_value_for_spec
    rw [hfr]
  have hm : essey_v4_pool.Pool.mode_for_spec t_tv0 (essey_v4_pool.Pool.set_faucet_grant t_tv0 cap p value
    world).1.val = essey_v4_pool.Pool.mode_for_spec t_tv0 p.val := by
    unfold essey_v4_pool.Pool.mode_for_spec
    rw [hfr]
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Admin.set_faucet_grant_admin_frame.ensures
  simp [Proofs.PoolAdmin.vk_version_eq, Proofs.PoolAdmin.vk_hash_eq, g10.1, g10.2, g11.1, g11.2, g12.1, g12.2, hb,
    hf, hm, BoundedNat.eq]

end essey_v4_pool_specs.Admin_Proofs
export essey_v4_pool_specs.Admin_Proofs (set_faucet_grant_admin_frame_correct)

