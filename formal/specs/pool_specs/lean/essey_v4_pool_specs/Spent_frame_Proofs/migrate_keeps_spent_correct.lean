-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=migrate_keeps_spent_correct sha256=4afcebb7ed1ab5478ce7b144996e03c6ce1e6679a746a4a1af5b91dc0a218b62
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem migrate_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (n : BoundedNat (2^256)) : essey_v4_pool_specs.Spent_frame.migrate_keeps_spent_correct t_tv0 cap p n :=
  by
  unfold essey_v4_pool_specs.Spent_frame.migrate_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.migrate.aborts t_tv0 cap p = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.migrate_keeps_spent.aborts
    cases essey_v4_pool.Pool.migrate.aborts t_tv0 cap p <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0
    (Proofs.PoolSpend.Step.migrate cap p (default : World) h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.migrate_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (migrate_keeps_spent_correct)

