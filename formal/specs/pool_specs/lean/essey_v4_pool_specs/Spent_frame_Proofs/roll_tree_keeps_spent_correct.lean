-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=roll_tree_keeps_spent_correct sha256=de90781247e6f7bf6401076d46cedf9f5494f107efbcaa1906e2b8773728c44c
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem roll_tree_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (n : BoundedNat (2^256)) (world : World) : essey_v4_pool_specs.Spent_frame.roll_tree_keeps_spent_correct t_tv0 p n world :=
  by
  unfold essey_v4_pool_specs.Spent_frame.roll_tree_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.roll_tree.aborts t_tv0 p world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.roll_tree_keeps_spent.aborts
    cases essey_v4_pool.Pool.roll_tree.aborts t_tv0 p world <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0 (Proofs.PoolSpend.Step.roll_tree p world h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.roll_tree_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (roll_tree_keeps_spent_correct)

