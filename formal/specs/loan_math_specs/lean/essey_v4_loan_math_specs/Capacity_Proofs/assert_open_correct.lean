-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Capacity
import Proofs.Capacity

-- sui-lean:obligation-fingerprint v1 name=assert_open_correct sha256=c9384ff1e1fc75d2e152f0a680ca5dd1884dc10f19078313f1257b1db7cec185
namespace essey_v4_loan_math_specs.Capacity_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem assert_open_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (feed_down : Bool) (pool_c : (_root_.essey_v4_pool.Pool.Pool t_tv0)) (pairs : BoundedNat (2^64)) (world : World) : essey_v4_loan_math_specs.Capacity.assert_open_correct t_tv0 feed_down pool_c pairs world :=
  by
  unfold essey_v4_loan_math_specs.Capacity.assert_open_correct
  intro hna
  have hno : essey_v4.Unpriced.assert_open.aborts t_tv0 feed_down pool_c pairs world = .NoAbort := by
    revert hna
    cases essey_v4.Unpriced.assert_open.aborts t_tv0 feed_down pool_c pairs world <;> simp
  have h := Proofs.Capacity.assert_open_returned t_tv0 feed_down pool_c pairs world hno
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_math_specs.Capacity.assert_open_spec.ensures
  rw [Proofs.Capacity.assert_open_world]
  cases feed_down with
  | true => rfl
  | false =>
    rcases h with h | h
    · cases h
    · rcases hR : essey_v4.Unpriced.in_reserve t_tv0 pool_c pairs world with ⟨b, w1⟩
      rw [hR] at h
      simp only at h
      subst h
      simp [hR]

end essey_v4_loan_math_specs.Capacity_Proofs
export essey_v4_loan_math_specs.Capacity_Proofs (assert_open_correct)

