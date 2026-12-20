-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=room_spend_keeps_spent_correct sha256=32a723933674530850822741a9ce074e7e651986d3028b516db759001336578a
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_spend_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (w : t_tv1) (root : BoundedNat (2^256)) (n0 : BoundedNat (2^256)) (n1 : BoundedNat (2^256)) (leaves : (List (BoundedNat (2^256)))) (encs : (List (List (BoundedNat (2^8))))) (n : BoundedNat (2^256)) (world : World) : essey_v4_pool_specs.Spent_frame.room_spend_keeps_spent_correct t_tv0 t_tv1 p w root n0 n1 leaves encs n world :=
  by
  unfold essey_v4_pool_specs.Spent_frame.room_spend_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.room_spend.aborts t_tv0 t_tv1 p w root n0 n1 leaves encs world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.room_spend_keeps_spent.aborts
    cases essey_v4_pool.Pool.room_spend.aborts t_tv0 t_tv1 p w root n0 n1 leaves encs world <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0 (Proofs.PoolSpend.Step.room_spend t_tv1 p w root n0 n1 leaves encs
    world h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.room_spend_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (room_spend_keeps_spent_correct)

