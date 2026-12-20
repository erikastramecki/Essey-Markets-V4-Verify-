-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=pin_vk_keeps_spent_correct sha256=0137e9d07a6256e06e5ce5d335186a517ee07bc078c4480b0459e0aeaea6252a
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem pin_vk_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey) (n : BoundedNat (2^256)) (world : World) : essey_v4_pool_specs.Spent_frame.pin_vk_keeps_spent_correct t_tv0 cap p vk n world :=
  by
  unfold essey_v4_pool_specs.Spent_frame.pin_vk_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.pin_vk.aborts t_tv0 cap p vk world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.pin_vk_keeps_spent.aborts
    cases essey_v4_pool.Pool.pin_vk.aborts t_tv0 cap p vk world <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0 (Proofs.PoolSpend.Step.pin_vk cap p vk world h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.pin_vk_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (pin_vk_keeps_spent_correct)

