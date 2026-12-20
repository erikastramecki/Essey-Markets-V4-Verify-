-- sui-lean:proof-source v1
import essey_v4_pool_specs.Nullifiers

-- sui-lean:obligation-fingerprint v1 name=mark_spent_correct sha256=38b58e9152263287e5c07319edc1d77959f2fed31f7b1db4c5321ebe40e9d896
namespace essey_v4_pool_specs.Nullifiers_Proofs

open essey_v4_pool.Pool in
theorem neq_of_check_spend_noabort (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Pool t_tv0) (root n0 n1 : BoundedNat (2^256)) (world : World)
    (h : check_spend.aborts t_tv0 p root n0 n1 world = .NoAbort) : BoundedNat.neq n0 n1 = true := by
  cases hne : BoundedNat.neq n0 n1
  · exfalso
    revert h
    unfold check_spend.aborts
    repeat' split
    all_goals simp_all
  · rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem mark_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (root : BoundedNat (2^256)) (n0 : BoundedNat (2^256)) (n1 : BoundedNat (2^256)) (world : World) : essey_v4_pool_specs.Nullifiers.mark_spent_correct t_tv0 p root n0 n1 world :=
  by
  unfold essey_v4_pool_specs.Nullifiers.mark_spent_correct
  intro hna
  have hno : essey_v4_pool.Pool.mark_spent.aborts t_tv0 p root n0 n1 world = .NoAbort := by
    revert hna
    cases essey_v4_pool.Pool.mark_spent.aborts t_tv0 p root n0 n1 world <;> simp
  have hcs : essey_v4_pool.Pool.check_spend.aborts t_tv0 p.val root n0 n1 world = .NoAbort := by
    cases hc : essey_v4_pool.Pool.check_spend.aborts t_tv0 p.val root n0 n1 world with
    | NoAbort => rfl
    | Aborted c =>
      exfalso
      revert hno
      unfold essey_v4_pool.Pool.mark_spent.aborts
      simp [hc]
  have hne := neq_of_check_spend_noabort t_tv0 p.val root n0 n1 world hcs
  have hne' : n0 ≠ n1 := fun h => (bn_neq_iff n0 n1).mp hne (h ▸ rfl)
  unfold essey_v4_pool_specs.Nullifiers.mark_spent_spec.ensures essey_v4_pool.Pool.mark_spent
    essey_v4_pool.Pool.is_spent_for_spec
  simp [hne, table_contains_add_same, table_contains_add_ne _ _ _ _ _ _ hne']

end essey_v4_pool_specs.Nullifiers_Proofs
export essey_v4_pool_specs.Nullifiers_Proofs (mark_spent_correct)
