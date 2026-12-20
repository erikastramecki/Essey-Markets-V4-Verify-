-- sui-lean:proof-source v1
import essey_v4_pool_specs.Vk_admin
import Proofs.PoolMake

-- sui-lean:obligation-fingerprint v1 name=fee_create_field_correct sha256=3f88f990b23d8e5a11e142c8c2a35f775f8705b02c3ad6d887f0f3d4309e7b52
namespace essey_v4_pool_specs.Vk_admin_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem fee_create_field_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v3_config.Fee_config.FeeAdminCap) (init_commit : BoundedNat (2^256)) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) : essey_v4_pool_specs.Vk_admin.fee_create_field_correct t_tv0 cap init_commit ctx world :=
  by
  unfold essey_v4_pool_specs.Vk_admin.fee_create_field_correct
  intro hna
  have hno : essey_v4_pool_specs.Vk_admin.fee_create_field.aborts t_tv0 cap init_commit ctx world = .NoAbort := by
    cases hs : essey_v4_pool_specs.Vk_admin.fee_create_field.aborts t_tv0 cap init_commit ctx world
    · rfl
    · rw [hs] at hna
      simp at hna
  have h : _root_.essey_v3_config.Fee_config.create.aborts t_tv0 cap init_commit ctx world = .NoAbort := by
    unfold essey_v4_pool_specs.Vk_admin.fee_create_field.aborts at hno
    cases hm : _root_.essey_v3_config.Fee_config.create.aborts t_tv0 cap init_commit ctx world
    · rfl
    · rw [hm] at hno
      cases hno
  obtain ⟨h0, hr, _⟩ := Proofs.PoolMake.fee_create_effect t_tv0 cap init_commit ctx world h
  unfold essey_v4_pool_specs.Vk_admin.fee_create_field.ensures
  have b0 : BoundedNat.neq init_commit (0 : BoundedNat (2^256)) = true := by
    show Bool.not (Nat.beq init_commit.val (0 : BoundedNat (2^256)).val) = true
    cases hb : Nat.beq init_commit.val (0 : BoundedNat (2^256)).val
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h0
  have br : BoundedNat.lt init_commit _root_.essey_v3_config.Domains.r = true := Nat.blt_eq.mpr hr
  simp [b0, br]

end essey_v4_pool_specs.Vk_admin_Proofs
export essey_v4_pool_specs.Vk_admin_Proofs (fee_create_field_correct)

