import Proofs.DoorFacts

/-! `std::u256::pow` on base 10, as the Pyth readers call it: for an exponent of at most 77 the square-and-multiply
loop returns `10 ^ e` and no step overflows a u256. -/
namespace Proofs.PowFacts

open Proofs.PriceFacts

theorem ten_pow_fits {e : Nat} (h : e ≤ 77) : 10 ^ e < 2 ^ 256 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide)

theorem pow_pred {b e : Nat} (h : 1 ≤ e) : b ^ e = b * b ^ (e - 1) := by
  cases e with
  | zero => omega
  | succ k => rw [Nat.pow_succ, Nat.mul_comm]; rfl

theorem pow_half {b e : Nat} (h : e % 2 = 0) : b ^ e = (b * b) ^ (e / 2) := by
  have hk : 2 * (e / 2) = e := by omega
  rw [← Nat.pow_two, ← Nat.pow_mul, hk]

/-- `10 ^ (k + 1) / m`, then `/ 10`, is `10 ^ k / m`: dropping one digit of the quotient is the floor at the
exponent below. -/
theorem div_ten (k m : Nat) : 10 ^ (k + 1) / m / 10 = 10 ^ k / m := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]

/-- A quotient of `10 ^ k` that does not fit in a u64 needs `k ≥ 20`. -/
theorem big_needs_20 {k m : Nat} (h : 2 ^ 64 ≤ 10 ^ k / m) : 20 ≤ k := by
  apply Nat.le_of_not_lt
  intro hk
  have h1 : 10 ^ k ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 10 ^ k / m ≤ 10 ^ k := Nat.div_le_self _ _
  have h3 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
  omega

/-- The first non-zero quotient on the way up is a single digit. -/
theorem next_small {k m : Nat} (hm : 0 < m) (h : 10 ^ k / m = 0) : 10 ^ (k + 1) / m < 10 := by
  have h1 : 10 ^ k < m := by
    rcases Nat.lt_or_ge (10 ^ k) m with h' | h'
    · exact h'
    · have := Nat.div_pos h' hm
      omega
  rw [Nat.div_lt_iff_lt_mul hm, Nat.pow_succ]
  omega

/-- `(n + d - 1) / d` is the least `k` with `n ≤ k * d`: the division rounds up. -/
theorem ceil_least (n d : Nat) (hd : 0 < d) :
    n ≤ (n + d - 1) / d * d ∧ ∀ k, n ≤ k * d → (n + d - 1) / d ≤ k := by
  constructor
  · have h1 := Nat.div_add_mod (n + d - 1) d
    have h2 := Nat.mod_lt (n + d - 1) hd
    rw [Nat.mul_comm] at h1
    omega
  · intro k hk
    have : (n + d - 1) / d < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd, Nat.add_mul]
      omega
    omega

/-- The loop of `std::u256::pow` from base `b`, exponent `e` and accumulator `r`: it returns `r * b ^ e` without
aborting whenever that product fits in a u256. -/
theorem pow_loop (e : Nat) : ∀ (b : BoundedNat (2^256)) (x : BoundedNat (2^8)) (r : BoundedNat (2^256)),
    x.val = e → 1 ≤ b.val → 1 ≤ r.val → r.val * b.val ^ e < 2^256 →
    (_root_.U256.pow.while_0 b x r).val = r.val * b.val ^ e ∧
      _root_.U256.pow.aborts.while_0 b x r = .NoAbort := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    intro b x r hx hb hr hfit
    have h0 : (0 : BoundedNat (2^8)).val = 0 := rfl
    have h1 : (1 : BoundedNat (2^8)).val = 1 := rfl
    have h2 : (2 : BoundedNat (2^8)).val = 2 := rfl
    have hma : BoundedNat.mod_aborts x (2 : BoundedNat (2^8)) = false := rfl
    have hda : BoundedNat.div_aborts x (2 : BoundedNat (2^8)) = false := rfl
    rw [_root_.U256.pow.while_0.eq_def, _root_.U256.pow.aborts.while_0.eq_def]
    simp only [bn_ge_decide_le, bn_eq_decide, bn_mod_val_eq, h0, h1, h2, hx, hma, hda]
    by_cases he : 1 ≤ e
    · by_cases hev : e % 2 = 0
      · have hsq := pow_half (b := b.val) hev
        have hbb : b.val * b.val < 2^256 := by
          have h3 : b.val * b.val ≤ (b.val * b.val) ^ (e / 2) := Nat.le_self_pow (by omega) _
          have h4 : (b.val * b.val) ^ (e / 2) ≤ r.val * (b.val * b.val) ^ (e / 2) := Nat.le_mul_of_pos_left _ hr
          rw [hsq] at hfit
          omega
        have hmv : (BoundedNat.mul b b).val = b.val * b.val := mul128 _ _ hbb
        have hmb : BoundedNat.mul_aborts b b = false := BoundedNat.mul_aborts_eq_false_of_lt _ _ hbb
        have hdv : (BoundedNat.div x (2 : BoundedNat (2^8))).val = e / 2 := by rw [divv, hx, h2]
        obtain ⟨hv, ha⟩ := ih (e / 2) (by omega) (BoundedNat.mul b b) (BoundedNat.div x (2 : BoundedNat (2^8))) r
          hdv (by rw [hmv]; exact Nat.mul_le_mul hb hb) hr (by rw [hmv, ← hsq]; exact hfit)
        simp only [he, hev, hmb, decide_true, if_true, Bool.false_eq_true, if_false]
        exact ⟨by rw [hv, hmv, ← hsq], ha⟩
      · have hsp := pow_pred (b := b.val) he
        have hrb : r.val * b.val < 2^256 := by
          have h3 : b.val ≤ b.val ^ e := Nat.le_self_pow (by omega) _
          have h4 : r.val * b.val ≤ r.val * b.val ^ e := Nat.mul_le_mul_left _ h3
          omega
        have hmv : (BoundedNat.mul r b).val = r.val * b.val := mul128 _ _ hrb
        have hmb : BoundedNat.mul_aborts r b = false := BoundedNat.mul_aborts_eq_false_of_lt _ _ hrb
        have hsa : BoundedNat.sub_aborts x (1 : BoundedNat (2^8)) = false :=
          (bn_sub_aborts_eq_false_iff_le _ _).mpr (by rw [hx, h1]; exact he)
        have hsv : (BoundedNat.sub x (1 : BoundedNat (2^8))).val = e - 1 := by
          show x.val - (1 : BoundedNat (2^8)).val = e - 1
          rw [hx, h1]
        have hre : r.val * b.val * b.val ^ (e - 1) = r.val * b.val ^ e := by rw [hsp, Nat.mul_assoc]
        obtain ⟨hv, ha⟩ := ih (e - 1) (by omega) b (BoundedNat.sub x (1 : BoundedNat (2^8))) (BoundedNat.mul r b)
          hsv hb (by rw [hmv]; exact Nat.mul_le_mul hr hb) (by rw [hmv, hre]; exact hfit)
        simp only [he, hev, hmb, hsa, decide_true, decide_false, if_true, Bool.false_eq_true, if_false]
        exact ⟨by rw [hv, hmv, hre], ha⟩
    · have hz : e = 0 := by omega
      have h10 : ¬ (1 ≤ 0) := by omega
      simp only [hz, h10, decide_false, Bool.false_eq_true, if_false, _root_.U256.pow.while_0.after,
        _root_.U256.pow.aborts.while_0.after, Nat.pow_zero, Nat.mul_one, and_self]

/-- `std::u256::pow(10, e)` is `10 ^ e` and does not abort, for every `e ≤ 77`. -/
theorem pow10_val (e : BoundedNat (2^8)) (h : e.val ≤ 77) :
    (_root_.U256.pow (10 : BoundedNat (2^256)) e).val = 10 ^ e.val ∧
      _root_.U256.pow.aborts (10 : BoundedNat (2^256)) e = .NoAbort := by
  have h10 : (10 : BoundedNat (2^256)).val = 10 := rfl
  have h1 : (1 : BoundedNat (2^256)).val = 1 := rfl
  obtain ⟨hv, ha⟩ := pow_loop e.val (10 : BoundedNat (2^256)) e (1 : BoundedNat (2^256)) rfl (by rw [h10]; decide)
    (by rw [h1]; decide) (by rw [h1, h10, Nat.one_mul]; exact ten_pow_fits h)
  unfold _root_.U256.pow _root_.U256.pow.aborts
  exact ⟨by rw [hv, h1, h10, Nat.one_mul], ha⟩

end Proofs.PowFacts
