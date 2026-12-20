import essey_v4_membership.Membership

/-! Arithmetic facts about the prover's bounded integers that the membership proofs share. -/
namespace Proofs.MembershipBase

theorem eq_dec {n : Nat} (a b : BoundedNat n) : BoundedNat.eq a b = decide (a.val = b.val) := by
  show Nat.beq a.val b.val = decide (a.val = b.val)
  cases h : Nat.beq a.val b.val with
  | true => simp [Nat.eq_of_beq_eq_true h]
  | false => simp [Nat.ne_of_beq_eq_false h]

theorem neq_dec {n : Nat} (a b : BoundedNat n) : BoundedNat.neq a b = decide (a.val ≠ b.val) := by
  show Bool.not (Nat.beq a.val b.val) = decide (a.val ≠ b.val)
  cases h : Nat.beq a.val b.val with
  | true => simp [Nat.eq_of_beq_eq_true h]
  | false => simp [Nat.ne_of_beq_eq_false h]

theorem lt_dec {n : Nat} (a b : BoundedNat n) : BoundedNat.lt a b = decide (a.val < b.val) := by
  show Nat.blt a.val b.val = decide (a.val < b.val)
  cases h : Nat.blt a.val b.val with
  | true => simp [Nat.blt_eq.mp h]
  | false =>
    have : ¬ a.val < b.val := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h
    simp [this]

theorem v8_0 : (0 : BoundedNat (2^8)).val = 0 := rfl

theorem v8_1 : (1 : BoundedNat (2^8)).val = 1 := rfl

theorem v8_2 : (2 : BoundedNat (2^8)).val = 2 := rfl

theorem v8_3 : (3 : BoundedNat (2^8)).val = 3 := rfl

theorem v8_4 : (4 : BoundedNat (2^8)).val = 4 := rfl

theorem v64_0 : (0 : BoundedNat (2^64)).val = 0 := rfl

theorem v64_1 : (1 : BoundedNat (2^64)).val = 1 := rfl

theorem v64_32 : (32 : BoundedNat (2^64)).val = 32 := rfl

theorem v256_0 : (0 : BoundedNat (2^256)).val = 0 := rfl

theorem v256_1 : (1 : BoundedNat (2^256)).val = 1 := rfl

/-- The BN254 scalar field order, `R` of membership.move:33. -/
def R : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- The generated constant for `R`. -/
abbrev RBig : BoundedNat (2^256) :=
  essey_v4_membership.Membership.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617

theorem r_val : RBig.val = R :=
  essey_v4_membership.Membership.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617_val

theorem add_aborts_iff {n : Nat} (a b : BoundedNat n) : BoundedNat.add_aborts a b = decide (¬ a.val + b.val < n) := by
  show Bool.not (Nat.blt (a.val + b.val) n) = decide (¬ a.val + b.val < n)
  cases h : Nat.blt (a.val + b.val) n with
  | true => simp [Nat.blt_eq.mp h]
  | false =>
    have : ¬ a.val + b.val < n := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h
    simp [this]

theorem mul_val_eq {n : Nat} (a b : BoundedNat n) {x y : Nat} (ha : a.val = x) (hb : b.val = y) :
    a.val * b.val = x * y := by
  rw [ha, hb]

end Proofs.MembershipBase
