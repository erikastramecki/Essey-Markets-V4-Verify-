-- sui-lean:proof-source v1
import essey_v4_pool_specs.Admin
import Proofs.PoolAdmin

-- sui-lean:obligation-fingerprint v1 name=pin_vk_pins_correct sha256=0c23bf9cf645e28476f675a0cd6277e92f48b5a9972a7e03c45dec5f9f6756d8
namespace essey_v4_pool_specs.Admin_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem pin_vk_pins_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey) (world : World) : essey_v4_pool_specs.Admin.pin_vk_pins_correct t_tv0 cap p vk world :=
  by
  unfold essey_v4_pool_specs.Admin.pin_vk_pins_correct
  intro hna
  have hno : essey_v4_pool_specs.Admin.pin_vk_pins.aborts t_tv0 cap p vk world = .NoAbort := by
    cases hs : essey_v4_pool_specs.Admin.pin_vk_pins.aborts t_tv0 cap p vk world
    · rfl
    · rw [hs] at hna
      simp at hna
  unfold essey_v4_pool_specs.Admin.pin_vk_pins.aborts at hno
  simp only [Proofs.PoolAdmin.vk_version_eq, Proofs.PoolAdmin.vk_hash_eq] at hno
  have h : essey_v4_pool.Pool.pin_vk.aborts t_tv0 cap p vk world = .NoAbort := by
    cases hm : essey_v4_pool.Pool.pin_vk.aborts t_tv0 cap p vk world
    · rfl
    · exfalso
      rw [hm] at hno
      simp only [] at hno
      revert hno
      repeat' split
      all_goals simp
  obtain ⟨hkk, hver, hhash, hoth, hb, hf, hm⟩ := Proofs.PoolAdmin.pin_vk_getters t_tv0 cap p vk world h
  rw [Proofs.PoolAdmin.known_kind_eq] at hkk
  have o10 := hoth (10 : BoundedNat (2^8)) (by decide)
  have o11 := hoth (11 : BoundedNat (2^8)) (by decide)
  have o12 := hoth (12 : BoundedNat (2^8)) (by decide)
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Admin.pin_vk_pins.ensures
  cases e10 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) (10 : BoundedNat (2^8)) <;>
    cases e11 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) (11 : BoundedNat (2^8)) <;>
    cases e12 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) (12 : BoundedNat (2^8)) <;>
    simp_all [Proofs.PoolAdmin.vk_version_eq, Proofs.PoolAdmin.vk_hash_eq,
      essey_v4_pool.Pool.balance_value_for_spec, essey_v4_pool.Pool.faucet_value_for_spec,
      essey_v4_pool.Pool.mode_for_spec, _root_.essey_v4_pool.Pool_vk.kind_js4,
      _root_.essey_v4_pool.Pool_vk.kind_dep, _root_.essey_v4_pool.Pool_vk.kind_js4c]

end essey_v4_pool_specs.Admin_Proofs
export essey_v4_pool_specs.Admin_Proofs (pin_vk_pins_correct)

