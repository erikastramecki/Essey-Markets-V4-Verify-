import essey_v4_membership.Membership
import Proofs.MembershipBase

/-! M9 of `membership.move`: the two horizons `assert_proved` offers the verifier (`horizons`, :285-288). The
near one is the end of the clock's hour, the far one an hour later, and the function aborts exactly when the far
one does not fit a u64. -/
namespace Proofs.MembershipHorizon

open essey_v4_membership.Membership Proofs.MembershipBase

/-- `HORIZON_STEP_MS` (membership.move:44). -/
def Hour : Nat := 3600000

theorem hour_val : large_uint_u64_3600000.val = Hour := large_uint_u64_3600000_val

/-- The end of the step that holds `now`, for any step length. -/
theorem step_end (now s : Nat) (hs : 0 < s) :
    now < (now / s + 1) * s ∧ (now / s + 1) * s ≤ now + s ∧ (now / s + 1) * s % s = 0 ∧
      (now / s + 2) * s = (now / s + 1) * s + s := by
  have h1 : now < (now / s + 1) * s := by
    have := Nat.lt_mul_div_succ now hs
    rw [Nat.mul_comm] at this
    exact this
  have h2 : now / s * s ≤ now := Nat.div_mul_le_self now s
  have h3 : (now / s + 1) * s = now / s * s + s := by rw [Nat.add_mul, Nat.one_mul]
  have h4 : (now / s + 2) * s = now / s * s + (s + s) := by rw [Nat.add_mul, Nat.two_mul]
  refine ⟨h1, ?_, Nat.mul_mod_left _ _, ?_⟩ <;> omega

/-- The quotient plus one never wraps: the step is at least 2 ms. -/
theorem quotient_fits (now : BoundedNat (2^64)) : now.val / Hour + 1 < 2^64 := by
  have h1 : now.val / Hour ≤ now.val / 2 := Nat.div_le_div_left (by decide : 2 ≤ Hour) (by decide)
  have h2 : now.val < 2^64 := now.property
  omega

theorem quotient_val (now : BoundedNat (2^64)) :
    (BoundedNat.add (BoundedNat.div now large_uint_u64_3600000) 1).val = now.val / Hour + 1 := by
  have hq : (BoundedNat.div now large_uint_u64_3600000).val = now.val / Hour := by
    show now.val / large_uint_u64_3600000.val = _
    rw [hour_val]
  have := BoundedNat.add_val_of_no_overflow (BoundedNat.div now large_uint_u64_3600000) (1 : BoundedNat (2^64))
    (by rw [v64_1, hq]; exact quotient_fits now)
  rw [v64_1, hq] at this
  exact this

theorem near_val (now : BoundedNat (2^64)) (h : (now.val / Hour + 1) * Hour < 2^64) :
    (BoundedNat.mul (BoundedNat.add (BoundedNat.div now large_uint_u64_3600000) 1) large_uint_u64_3600000).val =
      (now.val / Hour + 1) * Hour :=
  (BoundedNat.mul_val_of_no_overflow _ _
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (mul_val_eq _ _ (quotient_val now) hour_val)) h)).trans
    (mul_val_eq _ _ (quotient_val now) hour_val)

/-- The arithmetic of `horizons` when the far horizon fits: no step wraps. -/
theorem horizons_val (now : BoundedNat (2^64)) (h : (now.val / Hour + 2) * Hour < 2^64) :
    (horizons now).1.val = (now.val / Hour + 1) * Hour ∧ (horizons now).2.val = (now.val / Hour + 2) * Hour := by
  have hfar := (step_end now.val Hour (by decide)).2.2.2
  have hn : (now.val / Hour + 1) * Hour < 2^64 := by omega
  have ht7 := near_val now hn
  unfold horizons
  dsimp only
  refine ⟨ht7, ?_⟩
  have := BoundedNat.add_val_of_no_overflow (BoundedNat.mul (BoundedNat.add
    (BoundedNat.div now large_uint_u64_3600000) 1) large_uint_u64_3600000) large_uint_u64_3600000
    (by rw [ht7, hour_val]; omega)
  rw [ht7, hour_val] at this
  exact this.trans hfar.symm

/-- `horizons` returns exactly when the far horizon fits a u64. -/
theorem horizons_returns_iff (now : BoundedNat (2^64)) :
    horizons.aborts now = .NoAbort ↔ (now.val / Hour + 2) * Hour < 2^64 := by
  have hfar := (step_end now.val Hour (by decide)).2.2.2
  have d0 : BoundedNat.div_aborts now large_uint_u64_3600000 = false := by
    show Nat.beq large_uint_u64_3600000.val 0 = false
    rw [hour_val]
    rfl
  have a1 : BoundedNat.add_aborts (BoundedNat.div now large_uint_u64_3600000) (1 : BoundedNat (2^64)) = false := by
    have hq : (BoundedNat.div now large_uint_u64_3600000).val = now.val / Hour := by
      show now.val / large_uint_u64_3600000.val = _
      rw [hour_val]
    rw [add_aborts_iff, v64_1, hq]
    exact decide_eq_false (fun hn => hn (quotient_fits now))
  unfold horizons.aborts
  dsimp only
  rw [d0, a1]
  by_cases hm : (now.val / Hour + 1) * Hour < 2^64
  · have m0 : BoundedNat.mul_aborts (BoundedNat.add (BoundedNat.div now large_uint_u64_3600000) 1)
        large_uint_u64_3600000 = false :=
      BoundedNat.mul_aborts_eq_false_of_lt _ _
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (mul_val_eq _ _ (quotient_val now) hour_val)) hm)
    rw [m0, add_aborts_iff, near_val now hm, hour_val]
    by_cases hf : (now.val / Hour + 1) * Hour + Hour < 2^64
    · simp [hf]; omega
    · simp [hf]; omega
  · have m1 : BoundedNat.mul_aborts (BoundedNat.add (BoundedNat.div now large_uint_u64_3600000) 1)
        large_uint_u64_3600000 = true :=
      BoundedNat.mul_aborts_eq_true_of_le _ _
        (Nat.le_trans (Nat.le_of_not_lt hm) (Nat.le_of_eq (mul_val_eq _ _ (quotient_val now) hour_val).symm))
    rw [m1]
    simp
    omega

/-- M9: whenever `horizons` returns, the near horizon is later than the clock, at most one hour later, a whole
number of hours, and the far horizon is one hour after the near one. -/
theorem horizons_bracket (now : BoundedNat (2^64)) (h : horizons.aborts now = .NoAbort) :
    now.val < (horizons now).1.val ∧ (horizons now).1.val ≤ now.val + Hour ∧ (horizons now).1.val % Hour = 0 ∧
      (horizons now).2.val = (horizons now).1.val + Hour := by
  obtain ⟨h1, h2⟩ := horizons_val now ((horizons_returns_iff now).mp h)
  obtain ⟨f1, f2, f3, f4⟩ := step_end now.val Hour (by decide)
  rw [h1, h2]
  exact ⟨f1, f2, f3, f4⟩

end Proofs.MembershipHorizon
