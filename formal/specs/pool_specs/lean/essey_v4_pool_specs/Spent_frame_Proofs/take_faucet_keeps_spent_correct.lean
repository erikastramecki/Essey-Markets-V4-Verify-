-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=take_faucet_keeps_spent_correct sha256=0266bae40f5c9f5abacf1149bd8d49773044aa7c66ea086123b658dd21d6e6f6
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem take_faucet_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (ctx : (Mutation _root_.Tx_context.TxContext)) (n : BoundedNat (2^256)) (world : World) : essey_v4_pool_specs.Spent_frame.take_faucet_keeps_spent_correct t_tv0 cap p ctx n world :=
  by
  unfold essey_v4_pool_specs.Spent_frame.take_faucet_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.take_faucet.aborts t_tv0 cap p ctx world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.take_faucet_keeps_spent.aborts
    cases essey_v4_pool.Pool.take_faucet.aborts t_tv0 cap p ctx world <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0 (Proofs.PoolSpend.Step.take_faucet cap p ctx world h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.take_faucet_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (take_faucet_keeps_spent_correct)

