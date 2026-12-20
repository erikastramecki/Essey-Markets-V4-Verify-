-- sui-lean:proof-source v1
import essey_v4_pool_specs.Admin
import Proofs.PoolAdmin

-- sui-lean:obligation-fingerprint v1 name=set_mode_admin_frame_correct sha256=d097d05fc4ca3a21782fcdf6b598c276b46b47adf27efa4cd8552ff5eca489d9
namespace essey_v4_pool_specs.Admin_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem set_mode_admin_frame_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (mode : BoundedNat (2^8)) (world : World) : essey_v4_pool_specs.Admin.set_mode_admin_frame_correct t_tv0 cap p mode world :=
  by
  unfold essey_v4_pool_specs.Admin.set_mode_admin_frame_correct
  intro hna
  have hno : essey_v4_pool_specs.Admin.set_mode_admin_frame.aborts t_tv0 cap p mode world = .NoAbort := by
    cases hs : essey_v4_pool_specs.Admin.set_mode_admin_frame.aborts t_tv0 cap p mode world
    · rfl
    · rw [hs] at hna
      simp at hna
  unfold essey_v4_pool_specs.Admin.set_mode_admin_frame.aborts at hno
  simp only [Proofs.PoolAdmin.vk_version_eq, Proofs.PoolAdmin.vk_hash_eq] at hno
  have h : essey_v4_pool.Pool.set_mode.aborts t_tv0 cap p mode = .NoAbort := by
    cases hm : essey_v4_pool.Pool.set_mode.aborts t_tv0 cap p mode
    · rfl
    · exfalso
      rw [hm] at hno
      simp only [] at hno
      revert hno
      repeat' split
      all_goals simp
  have hk := Proofs.PoolAdmin.set_mode_vk t_tv0 cap p mode h
  have g := Proofs.PoolAdmin.getters_same t_tv0 p.val (essey_v4_pool.Pool.set_mode t_tv0 cap p mode).val world world
    hk rfl
  have g10 := g (10 : BoundedNat (2^8))
  have g11 := g (11 : BoundedNat (2^8))
  have g12 := g (12 : BoundedNat (2^8))
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Admin.set_mode_admin_frame.ensures
  simp [Proofs.PoolAdmin.vk_version_eq, Proofs.PoolAdmin.vk_hash_eq, g10.1, g10.2, g11.1, g11.2, g12.1, g12.2,
    BoundedNat.eq]

end essey_v4_pool_specs.Admin_Proofs
export essey_v4_pool_specs.Admin_Proofs (set_mode_admin_frame_correct)

