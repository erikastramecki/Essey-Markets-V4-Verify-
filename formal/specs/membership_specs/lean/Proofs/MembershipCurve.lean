import essey_v4_membership.Membership
import Proofs.MembershipBase
import Proofs.MembershipKey

/-! `addmod`, `mulmod` and `on_curve` (membership.move:355-378) are arithmetic modulo `R`: the curve test `rotate`
runs (membership.move:132) holds exactly when the point satisfies the twisted Edwards equation
`168700 x^2 + y^2 = 1 + 168696 x^2 y^2` modulo `R`, and none of the three aborts. -/

namespace Proofs.MembershipCurve

open essey_v4_membership.Membership Proofs.MembershipBase Proofs.MembershipKey

theorem r_pos : 0 < R := by decide

theorem r_twice : R + R < 2^256 := by decide

theorem ge_dec {n : Nat} (a b : BoundedNat n) : BoundedNat.ge a b = decide (b.val ≤ a.val) := by
  show Bool.not (Nat.blt a.val b.val) = decide (b.val ≤ a.val)
  cases h : Nat.blt a.val b.val with
  | true => simp [Nat.not_le.mpr (Nat.blt_eq.mp h)]
  | false =>
    have : ¬ a.val < b.val := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h
    simp [Nat.not_lt.mp this]

theorem gt_dec {n : Nat} (a b : BoundedNat n) : BoundedNat.gt a b = decide (b.val < a.val) := lt_dec b a

theorem sub_aborts_iff {n : Nat} (a b : BoundedNat n) : BoundedNat.sub_aborts a b = decide (a.val < b.val) :=
  lt_dec a b

/-- Sums and products may be reduced before they are reduced. -/
theorem add_cong {a a' b b' n : Nat} (ha : a % n = a' % n) (hb : b % n = b' % n) : (a + b) % n = (a' + b') % n := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem mul_cong {a a' b b' n : Nat} (ha : a % n = a' % n) (hb : b % n = b' % n) : (a * b) % n = (a' * b') % n := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

theorem add_plain (a b : BoundedNat (2^256)) (ha : a.val < R) (hb : b.val < R) :
    (BoundedNat.add a b).val = a.val + b.val :=
  BoundedNat.add_val_of_no_overflow a b (by have := r_twice; omega)

/-- `addmod` (membership.move:363-366) on two reduced values is their sum modulo `R`. -/
theorem addmod_val (a b : BoundedNat (2^256)) (ha : a.val < R) (hb : b.val < R) :
    (addmod a b).val = (a.val + b.val) % R := by
  have hadd := add_plain a b ha hb
  unfold addmod
  simp only [ge_dec, r_val, hadd]
  by_cases h : R ≤ a.val + b.val
  · rw [if_pos (by simp [h])]
    show (BoundedNat.add a b).val - RBig.val = _
    rw [hadd, r_val]
    have : a.val + b.val - R < R := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt this]
  · rw [if_neg (by simp [h]), hadd, Nat.mod_eq_of_lt (Nat.lt_of_not_le h)]

theorem addmod_lt (a b : BoundedNat (2^256)) (ha : a.val < R) (hb : b.val < R) : (addmod a b).val < R := by
  rw [addmod_val a b ha hb]
  exact Nat.mod_lt _ r_pos

/-- `addmod` on two reduced values does not abort. -/
theorem addmod_returns (a b : BoundedNat (2^256)) (ha : a.val < R) (hb : b.val < R) :
    addmod.aborts a b = .NoAbort := by
  have hs : a.val + b.val < 2^256 := by have := r_twice; omega
  have hadd := add_plain a b ha hb
  unfold addmod.aborts addmod.aborts.cont_0
  simp only [add_aborts_iff, sub_aborts_iff, ge_dec, r_val, hadd]
  by_cases h : R ≤ a.val + b.val
  · simp [hs, h, Nat.not_lt.mpr h]
  · simp [hs, h]

theorem land_one (k : BoundedNat (2^256)) : (BoundedNat.land k 1).val = k.val % 2 := by
  have h : k.val &&& (1 : BoundedNat (2^256)).val < 2^256 := by
    rw [v256_1, Nat.and_one_is_mod]
    omega
  unfold BoundedNat.land
  rw [dif_pos h]
  show k.val &&& (1 : BoundedNat (2^256)).val = _
  rw [v256_1, Nat.and_one_is_mod]

theorem shr_one (k : BoundedNat (2^256)) : (k >>> (1 : BoundedNat (2^8))).val = k.val / 2 := by
  rw [BoundedNat.shiftRight_bounded_val, v8_1, Nat.shiftRight_eq_div_pow]

theorem shr_one_returns (k : BoundedNat (2^256)) : BoundedNat.shr_bounded_aborts k (1 : BoundedNat (2^8)) = false := by
  show Bool.not (Nat.blt (1 : BoundedNat (2^8)).val (Nat.log2 (2^256))) = false
  rw [v8_1]
  decide

/-- One round of the double-and-add loop keeps `acc + base * k` modulo `R`. -/
theorem round (acc base k : Nat) :
    ((acc + base * (k % 2)) % R + (base + base) % R * (k / 2)) % R = (acc + base * k) % R := by
  have hk : acc + base * k = (acc + base * (k % 2)) + (base + base) * (k / 2) := by
    have h2 : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    have h3 : (base + base) * (k / 2) = base * (2 * (k / 2)) := by
      rw [← Nat.two_mul, Nat.mul_assoc, Nat.mul_left_comm]
    rw [h3, Nat.add_assoc, ← Nat.mul_add, Nat.add_comm (k % 2), ← h2]
  rw [hk]
  exact add_cong (Nat.mod_mod _ _) (mul_cong (Nat.mod_mod _ _) rfl)

/-- The loop of `mulmod` (membership.move:372-376) from reduced `acc` and `base`: it ends, does not abort, and
leaves `acc + base * k` modulo `R`. -/
theorem mulmod_loop : ∀ (n : Nat) (acc base k : BoundedNat (2^256)), k.val = n → acc.val < R → base.val < R →
    (mulmod.while_0 acc base k).val = (acc.val + base.val * n) % R ∧
      mulmod.aborts.while_0 acc base k = .NoAbort := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro acc base k hk ha hb
    rw [mulmod.while_0.eq_1, mulmod.aborts.while_0.eq_1]
    by_cases h0 : n = 0
    · have hg : BoundedNat.gt k (0 : BoundedNat (2^256)) = false := by
        rw [gt_dec, v256_0, hk, h0]
        rfl
      simp only [mulmod.aborts.while_0_step, hg, Bool.false_eq_true, if_false, mulmod.while_0.after,
        mulmod.aborts.while_0.after]
      rw [h0, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt ha]
      exact ⟨rfl, trivial⟩
    · have hg : BoundedNat.gt k (0 : BoundedNat (2^256)) = true := by
        rw [gt_dec, v256_0, hk]
        simp [Nat.pos_of_ne_zero h0]
      have hbb := addmod_lt base base hb hb
      have hkk : (k >>> (1 : BoundedNat (2^8))).val = n / 2 := by rw [shr_one, hk]
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hbit : BoundedNat.eq (BoundedNat.land k 1) (1 : BoundedNat (2^256)) = decide (n % 2 = 1) := by
        rw [eq_dec, land_one, v256_1, hk]
      simp only [mulmod.aborts.while_0_step, mulmod.aborts.while_0.cont_0, hg, if_true, hbit, shr_one_returns,
        addmod_returns base base hb hb, Bool.false_eq_true, if_false]
      by_cases hodd : n % 2 = 1
      · simp only [hodd, decide_true, if_true, addmod_returns acc base ha hb]
        have r := ih (n / 2) hlt (addmod acc base) (addmod base base) (k >>> (1 : BoundedNat (2^8))) hkk
          (addmod_lt acc base ha hb) hbb
        refine ⟨?_, r.2⟩
        rw [r.1, addmod_val acc base ha hb, addmod_val base base hb hb]
        have := round acc.val base.val n
        rw [hodd, Nat.mul_one] at this
        exact this
      · simp only [hodd, decide_false, Bool.false_eq_true, if_false]
        have r := ih (n / 2) hlt acc (addmod base base) (k >>> (1 : BoundedNat (2^8))) hkk ha hbb
        refine ⟨?_, r.2⟩
        rw [r.1, addmod_val base base hb hb]
        have he : n % 2 = 0 := by omega
        have := round acc.val base.val n
        rw [he, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt ha] at this
        exact this

theorem mod_r (a : BoundedNat (2^256)) : (BoundedNat.mod a RBig).val = a.val % R := by
  show a.val % RBig.val = _
  rw [r_val]

theorem mod_r_returns (a : BoundedNat (2^256)) : BoundedNat.mod_aborts a RBig = false := by
  show Nat.beq RBig.val 0 = false
  rw [r_val]
  decide

/-- `mulmod` (membership.move:368-378) is the product modulo `R`, for every pair of `u256` values. -/
theorem mulmod_val (a b : BoundedNat (2^256)) : (mulmod a b).val = (a.val * b.val) % R := by
  unfold mulmod
  have r := (mulmod_loop (b.val % R) 0 (BoundedNat.mod a RBig) (BoundedNat.mod b RBig) (mod_r b) (by rw [v256_0]; exact r_pos)
    (by rw [mod_r]; exact Nat.mod_lt _ r_pos)).1
  rw [r, v256_0, Nat.zero_add, mod_r, ← Nat.mul_mod]

theorem mulmod_lt (a b : BoundedNat (2^256)) : (mulmod a b).val < R := by
  rw [mulmod_val]
  exact Nat.mod_lt _ r_pos

/-- `mulmod` never aborts. -/
theorem mulmod_returns (a b : BoundedNat (2^256)) : mulmod.aborts a b = .NoAbort := by
  unfold mulmod.aborts
  rw [if_neg (by rw [mod_r_returns]; simp), if_neg (by rw [mod_r_returns]; simp)]
  exact (mulmod_loop (b.val % R) 0 (BoundedNat.mod a RBig) (BoundedNat.mod b RBig) (mod_r b)
    (by rw [v256_0]; exact r_pos) (by rw [mod_r]; exact Nat.mod_lt _ r_pos)).2

theorem a_val : large_uint_u256_168700.val = 168700 := large_uint_u256_168700_val

theorem d_val : large_uint_u256_168696.val = 168696 := large_uint_u256_168696_val

/-- The Baby Jubjub equation of membership.move:34-35 and :355-361, read modulo `R`:
`168700 x^2 + y^2 = 1 + 168696 x^2 y^2`. -/
def OnCurve (x y : Nat) : Prop :=
  (168700 * (x * x) + y * y) % R = (1 + 168696 * ((x * x) * (y * y))) % R

/-- `on_curve` (membership.move:355-361) is true exactly on the points of the curve, for every pair of `u256`
values. -/
theorem on_curve_iff (x y : BoundedNat (2^256)) : on_curve x y = true ↔ OnCurve x.val y.val := by
  have hl : (addmod (mulmod large_uint_u256_168700 (mulmod x x)) (mulmod y y)).val =
      (168700 * (x.val * x.val) + y.val * y.val) % R := by
    rw [addmod_val _ _ (mulmod_lt _ _) (mulmod_lt _ _), mulmod_val, mulmod_val, mulmod_val, a_val]
    exact add_cong (by rw [Nat.mod_mod]; exact mul_cong rfl (Nat.mod_mod _ _)) (Nat.mod_mod _ _)
  have hr : (addmod (1 : BoundedNat (2^256)) (mulmod large_uint_u256_168696 (mulmod (mulmod x x) (mulmod y y)))).val =
      (1 + 168696 * ((x.val * x.val) * (y.val * y.val))) % R := by
    rw [addmod_val _ _ (by rw [v256_1]; decide) (mulmod_lt _ _), mulmod_val, mulmod_val, mulmod_val, mulmod_val,
      d_val, v256_1]
    exact add_cong rfl (by
      rw [Nat.mod_mod]
      exact mul_cong rfl (by rw [Nat.mod_mod]; exact mul_cong (Nat.mod_mod _ _) (Nat.mod_mod _ _)))
  unfold on_curve OnCurve
  simp only [eq_dec, hl, hr, decide_eq_true_eq]

/-- `on_curve` never aborts. -/
theorem on_curve_returns (x y : BoundedNat (2^256)) : on_curve.aborts x y = .NoAbort := by
  unfold on_curve.aborts
  simp only [mulmod_returns]
  rw [addmod_returns _ _ (mulmod_lt _ _) (mulmod_lt _ _)]
  exact addmod_returns _ _ (by rw [v256_1]; decide) (mulmod_lt _ _)

/-- The point a `rotate` that returns stores is on the curve (membership.move:132): the stored issuer key satisfies
the twisted Edwards equation modulo `R`. -/
theorem rotate_on_curve (cap : Mutation PassAdminCap) (key : Mutation PassKey) (ax ay : BoundedNat (2^256))
    (world : World) (h : rotate.aborts cap key ax ay world = .NoAbort) :
    OnCurve (rotate cap key ax ay world).2.1.val.ax.val (rotate cap key ax ay world).2.1.val.ay.val := by
  rw [rotate_val cap key ax ay world h]
  exact (on_curve_iff ax ay).mp (rotate_checks cap key ax ay world h).2.2.2.1

end Proofs.MembershipCurve
