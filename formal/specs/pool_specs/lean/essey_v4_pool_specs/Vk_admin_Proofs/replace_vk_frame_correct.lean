-- sui-lean:proof-source v1
import essey_v4_pool_specs.Vk_admin
import Proofs.PoolMake

-- sui-lean:obligation-fingerprint v1 name=replace_vk_frame_correct sha256=9e47e1ce79fc7d24fb3b155bc719a34444d1f55c7965ed1f9bdbf8f525676fe9
namespace essey_v4_pool_specs.Vk_admin_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem replace_vk_frame_correct (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (vk : (Mutation _root_.essey_v4_pool.Pool_vk.VerifyingKey)) (vk_bytes : (List (BoundedNat (2^8)))) (world : World) : essey_v4_pool_specs.Vk_admin.replace_vk_frame_correct cap vk vk_bytes world :=
  by
  unfold essey_v4_pool_specs.Vk_admin.replace_vk_frame_correct
  intro hna
  have hno : essey_v4_pool_specs.Vk_admin.replace_vk_frame.aborts cap vk vk_bytes world = .NoAbort := by
    cases hs : essey_v4_pool_specs.Vk_admin.replace_vk_frame.aborts cap vk vk_bytes world
    · rfl
    · rw [hs] at hna
      simp at hna
  unfold essey_v4_pool_specs.Vk_admin.replace_vk_frame.aborts at hno
  simp only [_root_.Hash.blake2b256] at hno
  have h : essey_v4_pool.Pool.replace_vk.aborts cap vk vk_bytes world = .NoAbort := by
    cases hm : essey_v4_pool.Pool.replace_vk.aborts cap vk vk_bytes world
    · rfl
    · rw [hm] at hno
      cases hno
  have hv := Proofs.PoolMake.replace_vk_version cap vk vk_bytes world h
  obtain ⟨he, hw⟩ := Proofs.PoolMake.replace_vk_effect cap vk vk_bytes world
  unfold essey_v4_pool_specs.Vk_admin.replace_vk_frame.ensures
  simp only [_root_.Hash.blake2b256]
  rcases hr : essey_v4_pool.Pool.replace_vk cap vk vk_bytes world with ⟨nv, w2⟩
  rw [hr] at he hv
  dsimp only at he hv ⊢
  simp only [Bool.and_eq_true]
  have v1 : (1 : BoundedNat (2^128)).val = 1 := rfl
  have hold : (BoundedNat.convert (_root_.essey_v4_pool.Pool_vk.version vk.val) : BoundedNat (2^128)).val =
      vk.val.version.val := BoundedNat.convert_val_of_bound_le _ (by decide)
  have hnew : (BoundedNat.convert (_root_.essey_v4_pool.Pool_vk.version nv.val) : BoundedNat (2^128)).val =
      vk.val.version.val + 1 := by
    rw [BoundedNat.convert_val_of_bound_le _ (by decide)]
    exact hv
  have hadd : (BoundedNat.add (BoundedNat.convert (_root_.essey_v4_pool.Pool_vk.version vk.val) : BoundedNat (2^128))
      1).val = vk.val.version.val + 1 := by
    have hb := vk.val.version.property
    have := BoundedNat.add_val_of_no_overflow
      (BoundedNat.convert (_root_.essey_v4_pool.Pool_vk.version vk.val) : BoundedNat (2^128))
      (1 : BoundedNat (2^128)) (by rw [hold, v1]; show vk.val.version.val + 1 < 2^128; omega)
    rw [hold, v1] at this
    exact this
  refine eq_true ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · show Nat.beq _ _ = true
    rw [he]
    exact Nat.beq_refl _
  · show Nat.beq _ _ = true
    rw [hnew, hadd]
    exact Nat.beq_refl _
  · rw [he]
    exact beq_self_eq_true _
  · rw [he]
    exact beq_self_eq_true _

end essey_v4_pool_specs.Vk_admin_Proofs
export essey_v4_pool_specs.Vk_admin_Proofs (replace_vk_frame_correct)

