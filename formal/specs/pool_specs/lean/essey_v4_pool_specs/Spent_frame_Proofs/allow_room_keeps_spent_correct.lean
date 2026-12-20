-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=allow_room_keeps_spent_correct sha256=cc202b9161227eabf372568f59eebec1553bdc82138e8abbe96d87a17c14b2b3
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem allow_room_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (n : BoundedNat (2^256)) : essey_v4_pool_specs.Spent_frame.allow_room_keeps_spent_correct t_tv0 t_tv1 cap p n :=
  by
  unfold essey_v4_pool_specs.Spent_frame.allow_room_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.allow_room.aborts t_tv0 t_tv1 cap p = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.allow_room_keeps_spent.aborts
    cases essey_v4_pool.Pool.allow_room.aborts t_tv0 t_tv1 cap p <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0
    (Proofs.PoolSpend.Step.allow_room t_tv1 cap p (default : World) h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.allow_room_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (allow_room_keeps_spent_correct)

