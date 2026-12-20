-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=set_mode_keeps_spent_correct sha256=1c119d7914812e474e818120f782e3ea60fdcb42bcc959b58bbd2b980c8b9344
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem set_mode_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (mode : BoundedNat (2^8)) (n : BoundedNat (2^256)) : essey_v4_pool_specs.Spent_frame.set_mode_keeps_spent_correct t_tv0 cap p mode n :=
  by
  unfold essey_v4_pool_specs.Spent_frame.set_mode_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.set_mode.aborts t_tv0 cap p mode = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.set_mode_keeps_spent.aborts
    cases essey_v4_pool.Pool.set_mode.aborts t_tv0 cap p mode <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0
    (Proofs.PoolSpend.Step.set_mode cap p (default : World) mode h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.set_mode_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (set_mode_keeps_spent_correct)

