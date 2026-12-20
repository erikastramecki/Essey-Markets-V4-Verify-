-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=fund_faucet_keeps_spent_correct sha256=7877fef4c799c1c1d952fff70b241eb2d60f65f042c2bd07606c5e06213d7192
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem fund_faucet_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (c : (_root_.Coin.Coin t_tv0)) (n : BoundedNat (2^256)) (world : World) : essey_v4_pool_specs.Spent_frame.fund_faucet_keeps_spent_correct t_tv0 cap p c n world :=
  by
  unfold essey_v4_pool_specs.Spent_frame.fund_faucet_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.fund_faucet.aborts t_tv0 cap p c world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.fund_faucet_keeps_spent.aborts
    cases essey_v4_pool.Pool.fund_faucet.aborts t_tv0 cap p c world <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0 (Proofs.PoolSpend.Step.fund_faucet cap p c world h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.fund_faucet_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (fund_faucet_keeps_spent_correct)

