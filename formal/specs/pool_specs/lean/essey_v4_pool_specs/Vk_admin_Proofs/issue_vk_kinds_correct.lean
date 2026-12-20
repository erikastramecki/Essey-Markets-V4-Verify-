-- sui-lean:proof-source v1
import essey_v4_pool_specs.Vk_admin
import Proofs.PoolMake

-- sui-lean:obligation-fingerprint v1 name=issue_vk_kinds_correct sha256=eb416e1faa1dc25f3a0a0cd75f67592abcfc02e74632eda1aa2362e66d3e21f9
namespace essey_v4_pool_specs.Vk_admin_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem issue_vk_kinds_correct (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (kind : BoundedNat (2^8)) (vk_bytes : (List (BoundedNat (2^8)))) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) : essey_v4_pool_specs.Vk_admin.issue_vk_kinds_correct cap kind vk_bytes ctx world :=
  by
  unfold essey_v4_pool_specs.Vk_admin.issue_vk_kinds_correct
  intro hna
  have hno : essey_v4_pool_specs.Vk_admin.issue_vk_kinds.aborts cap kind vk_bytes ctx world = .NoAbort := by
    cases hs : essey_v4_pool_specs.Vk_admin.issue_vk_kinds.aborts cap kind vk_bytes ctx world
    · rfl
    · rw [hs] at hna
      simp at hna
  have hk := (Proofs.PoolMake.issue_vk_effect cap kind vk_bytes ctx world hno).1
  rw [Proofs.PoolAdmin.known_kind_eq] at hk
  unfold essey_v4_pool_specs.Vk_admin.issue_vk_kinds.ensures
  simp only [_root_.essey_v4_pool.Pool_vk.kind_js4, _root_.essey_v4_pool.Pool_vk.kind_dep,
    _root_.essey_v4_pool.Pool_vk.kind_js4c, Bool.or_eq_true] at hk
  rcases hk with (h1 | h1) | h1 <;> simp [h1]

end essey_v4_pool_specs.Vk_admin_Proofs
export essey_v4_pool_specs.Vk_admin_Proofs (issue_vk_kinds_correct)

