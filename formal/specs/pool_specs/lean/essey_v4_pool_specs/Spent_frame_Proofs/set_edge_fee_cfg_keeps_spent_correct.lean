-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=set_edge_fee_cfg_keeps_spent_correct sha256=21630ac9ea1c379aa574fba2e2d6988d21778e4f14255615e16c6a81fa3a9dfa
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem set_edge_fee_cfg_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (n : BoundedNat (2^256)) (world : World) : essey_v4_pool_specs.Spent_frame.set_edge_fee_cfg_keeps_spent_correct t_tv0 cap p cfg n world :=
  by
  unfold essey_v4_pool_specs.Spent_frame.set_edge_fee_cfg_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.set_edge_fee_cfg.aborts t_tv0 cap p cfg world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.set_edge_fee_cfg_keeps_spent.aborts
    cases essey_v4_pool.Pool.set_edge_fee_cfg.aborts t_tv0 cap p cfg world <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0 (Proofs.PoolSpend.Step.set_edge_fee_cfg cap p cfg world h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.set_edge_fee_cfg_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (set_edge_fee_cfg_keeps_spent_correct)

