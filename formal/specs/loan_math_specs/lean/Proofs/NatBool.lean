import Prelude.BoundedNat

/-! The Bool comparisons the generated models use (`Nat.beq`, `Nat.blt`, `Nat.ble`), read as propositions, and the
values of `BoundedNat` operations that stay in range. -/
namespace Proofs.NatBool

theorem beq_false_iff (a b : Nat) : (Nat.beq a b = false) ↔ a ≠ b := by
  constructor
  · intro h e
    rw [nat_beq_eq_true_of_eq e] at h
    cases h
  · exact nat_beq_eq_false_of_ne

theorem blt_false_iff (a b : Nat) : (Nat.blt a b = false) ↔ b ≤ a := by
  constructor
  · intro h
    exact Nat.le_of_not_lt (not_nat_lt_of_blt_eq_false h)
  · intro h
    exact nat_blt_eq_false (Nat.not_lt_of_ge h)

theorem ble_false_iff (a b : Nat) : (Nat.ble a b = false) ↔ b < a := by
  constructor
  · intro h
    apply Nat.lt_of_not_le
    intro hle
    rw [nat_ble_eq_true hle] at h
    cases h
  · intro h
    exact nat_ble_eq_false (Nat.not_le_of_gt h)

theorem beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · exact (decide_eq_false ((beq_false_iff a b).mp h)).symm
  · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm

theorem ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · exact (decide_eq_false (Nat.not_le_of_gt ((ble_false_iff a b).mp h))).symm
  · exact (decide_eq_true (Nat.le_of_ble_eq_true h)).symm

theorem blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  cases h : Nat.blt a b
  · exact (decide_eq_false (Nat.not_lt_of_ge ((blt_false_iff a b).mp h))).symm
  · exact (decide_eq_true (nat_lt_of_blt_eq_true h)).symm

theorem beq_self (a : Nat) : Nat.beq a a = true := nat_beq_eq_true_of_eq rfl

theorem two_pow_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide

theorem two_pow_128 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := by decide

theorem add_val {b : Nat} (x y : BoundedNat b) (h : x.val + y.val < b) :
    (BoundedNat.add x y).val = x.val + y.val := BoundedNat.add_val_of_no_overflow x y h

theorem mul_val {b : Nat} (x y : BoundedNat b) (h : x.val * y.val < b) :
    (BoundedNat.mul x y).val = x.val * y.val := BoundedNat.mul_val_of_no_overflow x y h

theorem conv_val {a b : Nat} [NeZero b] (x : BoundedNat a) (h : x.val < b) :
    (BoundedNat.convert x : BoundedNat b).val = x.val := BoundedNat.convert_val_of_lt x h

end Proofs.NatBool
