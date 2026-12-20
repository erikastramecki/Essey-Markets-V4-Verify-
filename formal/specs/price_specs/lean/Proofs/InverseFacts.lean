import Proofs.PowFacts
import Proofs.PythFacts

/-! The inverse Pyth lane: `pyth_oracle::invert_floor`, `scale_price` and `conf_ceil` as numbers, the concrete
result of `from_prices_inverse` and `read_inverse`, the mirror `unpriced::inverse_refused`, and `pyth_down`'s aborts.
Every statement is over the generated model of `move/v3/oracle_pyth/sources/pyth_oracle.move` and
`move/v4/loan/sources/unpriced.move`. -/
namespace Proofs.InverseFacts

open Proofs.PriceFacts Proofs.DoorFacts Proofs.PowFacts Proofs.PythFacts

/-- The exponent `invert_floor`'s first loop stops at, from `k`: the largest exponent at or below `k` whose
quotient `10 ^ (fe + out) / mag` fits in a u64 (or 0). -/
def downOut (fe mag : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if 2 ^ 64 ≤ 10 ^ (fe + (k + 1)) / mag then downOut fe mag k else k + 1

/-- The exponent the second loop stops at, from `k` with `n` steps left: the first exponent from `k` up whose
quotient is not zero, or 18. -/
def upOut (fe mag : Nat) : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => if 10 ^ (fe + k) / mag = 0 ∧ k < 18 then upOut fe mag n (k + 1) else k

/-- The exponent `invert_floor(mag, fe)` returns with. -/
def invOut (fe mag : Nat) : Nat := upOut fe mag (18 - downOut fe mag fe) (downOut fe mag fe)

theorem downOut_le (fe mag : Nat) : ∀ k, downOut fe mag k ≤ k := by
  intro k
  induction k with
  | zero => simp [downOut]
  | succ k ihk => unfold downOut; split <;> omega

theorem p_pow10_sum (a b : BoundedNat (2^64)) (h : a.val + b.val ≤ 77) :
    (essey_v3_oracle_pyth.Pyth_oracle.pow10_sum a b).val = 10 ^ (a.val + b.val) ∧
      essey_v3_oracle_pyth.Pyth_oracle.pow10_sum.aborts a b = .NoAbort := by
  have hadd : BoundedNat.add_aborts a b = false := (bn_add_aborts_eq_false_iff a b).mpr (by omega)
  have hav : (BoundedNat.add a b).val = a.val + b.val := add128 a b (by omega)
  have hca : BoundedNat.convert_aborts (bound_to := 2^8) (BoundedNat.add a b) = false :=
    (bn_convert_aborts_eq_false_iff _).mpr (by rw [hav]; omega)
  have hcv : (BoundedNat.convert (BoundedNat.add a b) : BoundedNat (2^8)).val = a.val + b.val := by
    rw [bn_convert_val_of_no_abort _ hca, hav]
  obtain ⟨hv, ha⟩ := pow10_val (BoundedNat.convert (BoundedNat.add a b)) (by rw [hcv]; omega)
  rw [hcv] at hv
  unfold essey_v3_oracle_pyth.Pyth_oracle.pow10_sum essey_v3_oracle_pyth.Pyth_oracle.pow10_sum.aborts
    essey_v3_oracle_pyth.Pyth_oracle.pow10 essey_v3_oracle_pyth.Pyth_oracle.pow10.aborts
  simp only [hadd, hca, Bool.false_eq_true, if_false]
  exact ⟨hv, ha⟩

/-- `10 ^ (a + b)` through the mirror's inline `pow10((a + b) as u8)`. -/
theorem u_pow10_add (a b : BoundedNat (2^64)) (h : a.val + b.val ≤ 77) :
    BoundedNat.add_aborts a b = false ∧
      BoundedNat.convert_aborts (bound_to := 2^8) (BoundedNat.add a b) = false ∧
      (essey_v4.Unpriced.pow10 (BoundedNat.convert (BoundedNat.add a b))).val = 10 ^ (a.val + b.val) ∧
      essey_v4.Unpriced.pow10.aborts (BoundedNat.convert (BoundedNat.add a b)) = .NoAbort := by
  have hadd : BoundedNat.add_aborts a b = false := (bn_add_aborts_eq_false_iff a b).mpr (by omega)
  have hav : (BoundedNat.add a b).val = a.val + b.val := add128 a b (by omega)
  have hca : BoundedNat.convert_aborts (bound_to := 2^8) (BoundedNat.add a b) = false :=
    (bn_convert_aborts_eq_false_iff _).mpr (by rw [hav]; omega)
  have hcv : (BoundedNat.convert (BoundedNat.add a b) : BoundedNat (2^8)).val = a.val + b.val := by
    rw [bn_convert_val_of_no_abort _ hca, hav]
  obtain ⟨hv, ha⟩ := pow10_val (BoundedNat.convert (BoundedNat.add a b)) (by rw [hcv]; omega)
  rw [hcv] at hv
  unfold essey_v4.Unpriced.pow10 essey_v4.Unpriced.pow10.aborts
  exact ⟨hadd, hca, hv, ha⟩

theorem c256 (a : BoundedNat (2^64)) : (BoundedNat.convert a : BoundedNat (2^256)).val = a.val :=
  BoundedNat.convert_val_of_bound_le a (by decide)

theorem quot_small {fe k m : Nat} (h : fe + k < 20) : 10 ^ (fe + k) / m < 2 ^ 64 := by
  have h1 : 10 ^ (fe + k) ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 10 ^ (fe + k) / m ≤ 10 ^ (fe + k) := Nat.div_le_self _ _
  have h3 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
  omega

/-- `invert_floor`'s first loop (`while (quote > cap) { out = out - 1; quote = quote / 10 }`) from exponent `k`
with `quote = 10 ^ (fe + k) / mag`: it does not abort and hands the second loop `downOut fe mag k` and that
exponent's quotient, which fits in a u64. -/
theorem p_loop0 (mag fe : BoundedNat (2^64)) (hm : 0 < mag.val) (hfe : fe.val ≤ 18) :
    ∀ (k : Nat) (out : BoundedNat (2^64)) (q : BoundedNat (2^256)), out.val = k → k ≤ fe.val →
      q.val = 10 ^ (fe.val + k) / mag.val →
      ∃ (o : BoundedNat (2^64)) (r : BoundedNat (2^256)), o.val = downOut fe.val mag.val k ∧
        r.val = 10 ^ (fe.val + o.val) / mag.val ∧ r.val < 2 ^ 64 ∧
        essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_0 out q mag fe =
          essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_1 o r mag fe ∧
        essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_0 out q mag fe =
          essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_1 o r mag fe := by
  have hcap := essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615_val
  have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have h10 : (10 : BoundedNat (2^256)).val = 10 := rfl
  intro k
  induction k with
  | zero =>
    intro out q hout _ hq
    have hs : q.val < 2 ^ 64 := by rw [hq]; exact quot_small (by omega)
    have hg : BoundedNat.gt q essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615 = false :=
      (bn_gt_eq_false_iff_le _ _).mpr (by rw [hcap]; omega)
    refine ⟨out, q, by rw [hout]; rfl, by rw [hq, hout], hs, ?_, ?_⟩
    · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_0.eq_def]
      simp only [hg, Bool.false_eq_true, if_false, essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_0.after]
    · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_0.eq_def]
      simp only [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_0_step, hg, Bool.false_eq_true,
        if_false, essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_0.after]
  | succ k ih =>
    intro out q hout hk hq
    by_cases hbig : 2 ^ 64 ≤ 10 ^ (fe.val + (k + 1)) / mag.val
    · have hg : BoundedNat.gt q essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615 = true :=
        (bn_gt_iff _ _).mpr (by rw [hcap, hq]; omega)
      have h20 := big_needs_20 hbig
      have hsa : BoundedNat.sub_aborts out (1 : BoundedNat (2^64)) = false :=
        (bn_sub_aborts_eq_false_iff_le _ _).mpr (by rw [hout, h1]; omega)
      have hda : BoundedNat.div_aborts q (10 : BoundedNat (2^256)) = false := rfl
      have hsv : (BoundedNat.sub out (1 : BoundedNat (2^64))).val = k := by
        rw [bn_sub_val_eq, hout, h1]; omega
      have hdv : (BoundedNat.div q (10 : BoundedNat (2^256))).val = 10 ^ (fe.val + k) / mag.val := by
        rw [divv, hq, h10, show fe.val + (k + 1) = (fe.val + k) + 1 by omega, div_ten]
      obtain ⟨o, r, ho, hr, hrs, hv, ha⟩ := ih (BoundedNat.sub out (1 : BoundedNat (2^64)))
        (BoundedNat.div q (10 : BoundedNat (2^256))) hsv (by omega) hdv
      refine ⟨o, r, ?_, hr, hrs, ?_, ?_⟩
      · rw [ho]; simp only [downOut, hbig, if_true]
      · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_0.eq_def]
        simp only [hg, if_true]
        exact hv
      · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_0.eq_def]
        simp only [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_0_step, hg, hsa, hda, if_true,
          Bool.false_eq_true, if_false]
        exact ha
    · have hs : q.val < 2 ^ 64 := by rw [hq]; omega
      have hg : BoundedNat.gt q essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615 = false :=
        (bn_gt_eq_false_iff_le _ _).mpr (by rw [hcap]; omega)
      refine ⟨out, q, ?_, by rw [hq, hout], hs, ?_, ?_⟩
      · rw [hout]; simp only [downOut, hbig, if_false]
      · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_0.eq_def]
        simp only [hg, Bool.false_eq_true, if_false, essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_0.after]
      · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_0.eq_def]
        simp only [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_0_step, hg, Bool.false_eq_true,
          if_false, essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_0.after]

/-- `invert_floor`'s second loop (`while (quote == 0 && out < 18) { out = out + 1; quote = 10^(fe+out) / mag }`)
from exponent `out` with `n = 18 - out` steps left and a quotient that fits: it does not abort and stops at
`upOut fe mag n out`, with that exponent's quotient, which still fits in a u64. -/
theorem p_loop1 (mag fe : BoundedNat (2^64)) (hm : 0 < mag.val) (hfe : fe.val ≤ 18) :
    ∀ (n : Nat) (out : BoundedNat (2^64)) (q : BoundedNat (2^256)), 18 - out.val = n → out.val ≤ 18 →
      q.val = 10 ^ (fe.val + out.val) / mag.val → q.val < 2 ^ 64 →
      ∃ (o : BoundedNat (2^64)) (r : BoundedNat (2^256)), o.val = upOut fe.val mag.val n out.val ∧ o.val ≤ 18 ∧
        r.val = 10 ^ (fe.val + o.val) / mag.val ∧ r.val < 2 ^ 64 ∧
        essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_1 out q mag fe =
          essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_1.after o r ∧
        essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_1 out q mag fe =
          essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_1.after o r := by
  have h0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have h18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  intro n
  induction n with
  | zero =>
    intro out q hn hout hq hs
    have hlt : BoundedNat.lt out (18 : BoundedNat (2^64)) = false :=
      (bn_lt_eq_false_iff_le _ _).mpr (by rw [h18]; omega)
    refine ⟨out, q, rfl, hout, hq, hs, ?_, ?_⟩
    · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_1.eq_def]
      simp only [hlt, ite_self, Bool.false_eq_true, if_false]
    · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_1.eq_def]
      simp only [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_1_step, hlt, ite_self,
        Bool.false_eq_true, if_false]
  | succ n ih =>
    intro out q hn hout hq hs
    have hol : out.val < 18 := by omega
    by_cases hz : q.val = 0
    · have heq : BoundedNat.eq q (0 : BoundedNat (2^256)) = true := (bn_eq_iff _ _).mpr (by rw [hz, h0])
      have hlt : BoundedNat.lt out (18 : BoundedNat (2^64)) = true := (bn_lt_iff _ _).mpr (by rw [h18]; exact hol)
      have hadd : BoundedNat.add_aborts out (1 : BoundedNat (2^64)) = false :=
        (bn_add_aborts_eq_false_iff _ _).mpr (by rw [h1]; omega)
      have hav : (BoundedNat.add out (1 : BoundedNat (2^64))).val = out.val + 1 := by
        rw [add128 _ _ (by rw [h1]; omega), h1]
      obtain ⟨hpv, hpa⟩ := p_pow10_sum fe (BoundedNat.add out (1 : BoundedNat (2^64))) (by rw [hav]; omega)
      have hda : BoundedNat.div_aborts (essey_v3_oracle_pyth.Pyth_oracle.pow10_sum fe
          (BoundedNat.add out (1 : BoundedNat (2^64)))) (BoundedNat.convert mag : BoundedNat (2^256)) = false :=
        (bn_div_aborts_eq_false_iff _ _).mpr (by rw [c256]; omega)
      have hqv : (BoundedNat.div (essey_v3_oracle_pyth.Pyth_oracle.pow10_sum fe
          (BoundedNat.add out (1 : BoundedNat (2^64)))) (BoundedNat.convert mag : BoundedNat (2^256))).val =
          10 ^ (fe.val + (BoundedNat.add out (1 : BoundedNat (2^64))).val) / mag.val := by
        rw [divv, hpv, c256]
      have hz' : 10 ^ (fe.val + out.val) / mag.val = 0 := by rw [← hq]; exact hz
      have hsm : 10 ^ (fe.val + (BoundedNat.add out (1 : BoundedNat (2^64))).val) / mag.val < 2 ^ 64 := by
        rw [hav, ← Nat.add_assoc]
        have := next_small hm hz'
        omega
      obtain ⟨o, r, ho, ho18, hr, hrs, hv, ha⟩ := ih (BoundedNat.add out (1 : BoundedNat (2^64)))
        (BoundedNat.div (essey_v3_oracle_pyth.Pyth_oracle.pow10_sum fe (BoundedNat.add out (1 : BoundedNat (2^64))))
          (BoundedNat.convert mag : BoundedNat (2^256))) (by rw [hav]; omega) (by rw [hav]; omega) hqv
        (by rw [hqv]; exact hsm)
      refine ⟨o, r, ?_, ho18, hr, hrs, ?_, ?_⟩
      · rw [ho, hav]; simp only [upOut, hz', hol, and_self, if_true]
      · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_1.eq_def]
        simp only [heq, hlt, if_true]
        exact hv
      · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_1.eq_def]
        simp only [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_1_step, heq, hlt, hadd, hpa, hda,
          if_true, Bool.false_eq_true, if_false]
        exact ha
    · have heq : BoundedNat.eq q (0 : BoundedNat (2^256)) = false :=
        (bn_eq_eq_false_iff _ _).mpr (by rw [h0]; exact hz)
      have hz' : ¬ 10 ^ (fe.val + out.val) / mag.val = 0 := by rw [← hq]; exact hz
      refine ⟨out, q, ?_, hout, hq, hs, ?_, ?_⟩
      · simp only [upOut, hz', false_and, if_false]
      · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_1.eq_def]
        simp only [heq, Bool.false_eq_true, if_false]
      · rw [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_1.eq_def]
        simp only [essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_1_step, heq, Bool.false_eq_true,
          if_false]

/-- `pyth_oracle::invert_floor(mag, fe)` for `mag > 0` and `fe ≤ 18` (what `from_prices_inverse` passes
once `rejected_forward` is false): the returned exponent is `invOut fe mag ≤ 18`, its quotient
`⌊10 ^ (fe + out) / mag⌋` fits in a u64, the call returns exactly when that quotient is positive and otherwise
aborts 45_501, and where it returns it returns that quotient and that exponent. -/
theorem p_invert_floor (mag fe : BoundedNat (2^64)) (hm : 0 < mag.val) (hfe : fe.val ≤ 18) :
    invOut fe.val mag.val ≤ 18 ∧ 10 ^ (fe.val + invOut fe.val mag.val) / mag.val < 2 ^ 64 ∧
    (essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts mag fe = .NoAbort ↔
      0 < 10 ^ (fe.val + invOut fe.val mag.val) / mag.val) ∧
    (10 ^ (fe.val + invOut fe.val mag.val) / mag.val = 0 →
      essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts mag fe =
        .Aborted { code := essey_v3_oracle_pyth.Pyth_oracle.large_uint_u64_45501 }) ∧
    (0 < 10 ^ (fe.val + invOut fe.val mag.val) / mag.val →
      (essey_v3_oracle_pyth.Pyth_oracle.invert_floor mag fe).1.val =
        10 ^ (fe.val + invOut fe.val mag.val) / mag.val ∧
      (essey_v3_oracle_pyth.Pyth_oracle.invert_floor mag fe).2.val = invOut fe.val mag.val) := by
  have h0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  obtain ⟨hpv, hpa⟩ := p_pow10_sum fe fe (by omega)
  have hda : BoundedNat.div_aborts (essey_v3_oracle_pyth.Pyth_oracle.pow10_sum fe fe)
      (BoundedNat.convert mag : BoundedNat (2^256)) = false :=
    (bn_div_aborts_eq_false_iff _ _).mpr (by rw [c256]; omega)
  obtain ⟨o, r, ho, hr, hrs, hv, ha⟩ := p_loop0 mag fe hm hfe fe.val fe
    (BoundedNat.div (essey_v3_oracle_pyth.Pyth_oracle.pow10_sum fe fe) (BoundedNat.convert mag : BoundedNat (2^256)))
    rfl (Nat.le_refl _) (by rw [divv, hpv, c256])
  have hofe : o.val ≤ 18 := by have := downOut_le fe.val mag.val fe.val; omega
  obtain ⟨o2, r2, ho2, ho218, hr2, hr2s, hv2, ha2⟩ := p_loop1 mag fe hm hfe (18 - o.val) o r rfl hofe hr hrs
  have hinv : o2.val = invOut fe.val mag.val := by rw [ho2, ho]; rfl
  rw [hinv] at hr2 ho218
  have hcv : BoundedNat.convert_aborts (bound_to := 2^64) r2 = false :=
    (bn_convert_aborts_eq_false_iff _).mpr hr2s
  unfold essey_v3_oracle_pyth.Pyth_oracle.invert_floor essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts
  simp only [hpa, hda, Bool.false_eq_true, if_false, hv, ha, hv2, ha2]
  unfold essey_v3_oracle_pyth.Pyth_oracle.invert_floor.while_1.after
    essey_v3_oracle_pyth.Pyth_oracle.invert_floor.aborts.while_1.after
  refine ⟨ho218, by rw [← hr2]; exact hr2s, ?_, ?_, ?_⟩
  · by_cases hp : 0 < r2.val
    · have hg : BoundedNat.gt r2 (0 : BoundedNat (2^256)) = true := (bn_gt_iff _ _).mpr (by rw [h0]; exact hp)
      simp only [hg, hcv, if_true, Bool.false_eq_true, if_false, true_iff]
      rw [← hr2]; exact hp
    · have hg : BoundedNat.gt r2 (0 : BoundedNat (2^256)) = false :=
        (bn_gt_eq_false_iff_le _ _).mpr (by rw [h0]; omega)
      simp only [hg, Bool.false_eq_true, if_false]
      rw [← hr2]
      simp only [reduceCtorEq, false_iff]
      exact hp
  · intro hz
    have hg : BoundedNat.gt r2 (0 : BoundedNat (2^256)) = false :=
      (bn_gt_eq_false_iff_le _ _).mpr (by rw [h0, hr2, hz]; exact Nat.le_refl 0)
    simp only [hg, Bool.false_eq_true, if_false]
  · intro hp
    have hg : BoundedNat.gt r2 (0 : BoundedNat (2^256)) = true := (bn_gt_iff _ _).mpr (by rw [h0, hr2]; exact hp)
    simp only [hg, if_true]
    exact ⟨by rw [bn_convert_val_of_no_abort _ hcv, hr2], hinv⟩

/-- The mirror `unpriced::invert_floor`'s first loop: as `p_loop0`. -/
theorem u_loop0 (mag fe : BoundedNat (2^64)) (hm : 0 < mag.val) (hfe : fe.val ≤ 18) :
    ∀ (k : Nat) (out : BoundedNat (2^64)) (q : BoundedNat (2^256)), out.val = k → k ≤ fe.val →
      q.val = 10 ^ (fe.val + k) / mag.val →
      ∃ (o : BoundedNat (2^64)) (r : BoundedNat (2^256)), o.val = downOut fe.val mag.val k ∧
        r.val = 10 ^ (fe.val + o.val) / mag.val ∧ r.val < 2 ^ 64 ∧
        essey_v4.Unpriced.invert_floor.while_0 out q mag fe =
          essey_v4.Unpriced.invert_floor.while_1 o r mag fe ∧
        essey_v4.Unpriced.invert_floor.aborts.while_0 out q mag fe =
          essey_v4.Unpriced.invert_floor.aborts.while_1 o r mag fe := by
  have hcap := essey_v4.Unpriced.large_uint_u256_18446744073709551615_val
  have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have h10 : (10 : BoundedNat (2^256)).val = 10 := rfl
  intro k
  induction k with
  | zero =>
    intro out q hout _ hq
    have hs : q.val < 2 ^ 64 := by rw [hq]; exact quot_small (by omega)
    have hg : BoundedNat.gt q essey_v4.Unpriced.large_uint_u256_18446744073709551615 = false :=
      (bn_gt_eq_false_iff_le _ _).mpr (by rw [hcap]; omega)
    refine ⟨out, q, by rw [hout]; rfl, by rw [hq, hout], hs, ?_, ?_⟩
    · rw [essey_v4.Unpriced.invert_floor.while_0.eq_def]
      simp only [hg, Bool.false_eq_true, if_false, essey_v4.Unpriced.invert_floor.while_0.after]
    · rw [essey_v4.Unpriced.invert_floor.aborts.while_0.eq_def]
      simp only [essey_v4.Unpriced.invert_floor.aborts.while_0_step, hg, Bool.false_eq_true,
        if_false, essey_v4.Unpriced.invert_floor.aborts.while_0.after]
  | succ k ih =>
    intro out q hout hk hq
    by_cases hbig : 2 ^ 64 ≤ 10 ^ (fe.val + (k + 1)) / mag.val
    · have hg : BoundedNat.gt q essey_v4.Unpriced.large_uint_u256_18446744073709551615 = true :=
        (bn_gt_iff _ _).mpr (by rw [hcap, hq]; omega)
      have h20 := big_needs_20 hbig
      have hsa : BoundedNat.sub_aborts out (1 : BoundedNat (2^64)) = false :=
        (bn_sub_aborts_eq_false_iff_le _ _).mpr (by rw [hout, h1]; omega)
      have hda : BoundedNat.div_aborts q (10 : BoundedNat (2^256)) = false := rfl
      have hsv : (BoundedNat.sub out (1 : BoundedNat (2^64))).val = k := by
        rw [bn_sub_val_eq, hout, h1]; omega
      have hdv : (BoundedNat.div q (10 : BoundedNat (2^256))).val = 10 ^ (fe.val + k) / mag.val := by
        rw [divv, hq, h10, show fe.val + (k + 1) = (fe.val + k) + 1 by omega, div_ten]
      obtain ⟨o, r, ho, hr, hrs, hv, ha⟩ := ih (BoundedNat.sub out (1 : BoundedNat (2^64)))
        (BoundedNat.div q (10 : BoundedNat (2^256))) hsv (by omega) hdv
      refine ⟨o, r, ?_, hr, hrs, ?_, ?_⟩
      · rw [ho]; simp only [downOut, hbig, if_true]
      · rw [essey_v4.Unpriced.invert_floor.while_0.eq_def]
        simp only [hg, if_true]
        exact hv
      · rw [essey_v4.Unpriced.invert_floor.aborts.while_0.eq_def]
        simp only [essey_v4.Unpriced.invert_floor.aborts.while_0_step, hg, hsa, hda, if_true,
          Bool.false_eq_true, if_false]
        exact ha
    · have hs : q.val < 2 ^ 64 := by rw [hq]; omega
      have hg : BoundedNat.gt q essey_v4.Unpriced.large_uint_u256_18446744073709551615 = false :=
        (bn_gt_eq_false_iff_le _ _).mpr (by rw [hcap]; omega)
      refine ⟨out, q, ?_, by rw [hq, hout], hs, ?_, ?_⟩
      · rw [hout]; simp only [downOut, hbig, if_false]
      · rw [essey_v4.Unpriced.invert_floor.while_0.eq_def]
        simp only [hg, Bool.false_eq_true, if_false, essey_v4.Unpriced.invert_floor.while_0.after]
      · rw [essey_v4.Unpriced.invert_floor.aborts.while_0.eq_def]
        simp only [essey_v4.Unpriced.invert_floor.aborts.while_0_step, hg, Bool.false_eq_true,
          if_false, essey_v4.Unpriced.invert_floor.aborts.while_0.after]

/-- The mirror's second loop: as `p_loop1`, with `pow10((fe + out) as u8)` inline. -/
theorem u_loop1 (mag fe : BoundedNat (2^64)) (hm : 0 < mag.val) (hfe : fe.val ≤ 18) :
    ∀ (n : Nat) (out : BoundedNat (2^64)) (q : BoundedNat (2^256)), 18 - out.val = n → out.val ≤ 18 →
      q.val = 10 ^ (fe.val + out.val) / mag.val → q.val < 2 ^ 64 →
      ∃ (o : BoundedNat (2^64)) (r : BoundedNat (2^256)), o.val = upOut fe.val mag.val n out.val ∧ o.val ≤ 18 ∧
        r.val = 10 ^ (fe.val + o.val) / mag.val ∧ r.val < 2 ^ 64 ∧
        essey_v4.Unpriced.invert_floor.while_1 out q mag fe = essey_v4.Unpriced.invert_floor.while_1.after o r ∧
        essey_v4.Unpriced.invert_floor.aborts.while_1 out q mag fe =
          essey_v4.Unpriced.invert_floor.aborts.while_1.after o r := by
  have h0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have h18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  intro n
  induction n with
  | zero =>
    intro out q hn hout hq hs
    have hlt : BoundedNat.lt out (18 : BoundedNat (2^64)) = false :=
      (bn_lt_eq_false_iff_le _ _).mpr (by rw [h18]; omega)
    refine ⟨out, q, rfl, hout, hq, hs, ?_, ?_⟩
    · rw [essey_v4.Unpriced.invert_floor.while_1.eq_def]
      simp only [hlt, ite_self, Bool.false_eq_true, if_false]
    · rw [essey_v4.Unpriced.invert_floor.aborts.while_1.eq_def]
      simp only [essey_v4.Unpriced.invert_floor.aborts.while_1_step, hlt, ite_self, Bool.false_eq_true, if_false]
  | succ n ih =>
    intro out q hn hout hq hs
    have hol : out.val < 18 := by omega
    by_cases hz : q.val = 0
    · have heq : BoundedNat.eq q (0 : BoundedNat (2^256)) = true := (bn_eq_iff _ _).mpr (by rw [hz, h0])
      have hlt : BoundedNat.lt out (18 : BoundedNat (2^64)) = true := (bn_lt_iff _ _).mpr (by rw [h18]; exact hol)
      have hadd : BoundedNat.add_aborts out (1 : BoundedNat (2^64)) = false :=
        (bn_add_aborts_eq_false_iff _ _).mpr (by rw [h1]; omega)
      have hav : (BoundedNat.add out (1 : BoundedNat (2^64))).val = out.val + 1 := by
        rw [add128 _ _ (by rw [h1]; omega), h1]
      obtain ⟨hfa, hca, hpv, hpa⟩ := u_pow10_add fe (BoundedNat.add out (1 : BoundedNat (2^64)))
        (by rw [hav]; omega)
      have hda : BoundedNat.div_aborts (essey_v4.Unpriced.pow10
          (BoundedNat.convert (BoundedNat.add fe (BoundedNat.add out (1 : BoundedNat (2^64))))))
          (BoundedNat.convert mag : BoundedNat (2^256)) = false :=
        (bn_div_aborts_eq_false_iff _ _).mpr (by rw [c256]; omega)
      have hqv : (BoundedNat.div (essey_v4.Unpriced.pow10
          (BoundedNat.convert (BoundedNat.add fe (BoundedNat.add out (1 : BoundedNat (2^64))))))
          (BoundedNat.convert mag : BoundedNat (2^256))).val =
          10 ^ (fe.val + (BoundedNat.add out (1 : BoundedNat (2^64))).val) / mag.val := by
        rw [divv, hpv, c256]
      have hz' : 10 ^ (fe.val + out.val) / mag.val = 0 := by rw [← hq]; exact hz
      have hsm : 10 ^ (fe.val + (BoundedNat.add out (1 : BoundedNat (2^64))).val) / mag.val < 2 ^ 64 := by
        rw [hav, ← Nat.add_assoc]
        have := next_small hm hz'
        omega
      obtain ⟨o, r, ho, ho18, hr, hrs, hv, ha⟩ := ih (BoundedNat.add out (1 : BoundedNat (2^64)))
        (BoundedNat.div (essey_v4.Unpriced.pow10
          (BoundedNat.convert (BoundedNat.add fe (BoundedNat.add out (1 : BoundedNat (2^64))))))
          (BoundedNat.convert mag : BoundedNat (2^256))) (by rw [hav]; omega) (by rw [hav]; omega) hqv
        (by rw [hqv]; exact hsm)
      refine ⟨o, r, ?_, ho18, hr, hrs, ?_, ?_⟩
      · rw [ho, hav]; simp only [upOut, hz', hol, and_self, if_true]
      · rw [essey_v4.Unpriced.invert_floor.while_1.eq_def]
        simp only [heq, hlt, if_true]
        exact hv
      · rw [essey_v4.Unpriced.invert_floor.aborts.while_1.eq_def]
        simp only [essey_v4.Unpriced.invert_floor.aborts.while_1_step, heq, hlt, hadd, hfa, hca, hpa, hda,
          if_true, Bool.false_eq_true, if_false]
        exact ha
    · have heq : BoundedNat.eq q (0 : BoundedNat (2^256)) = false :=
        (bn_eq_eq_false_iff _ _).mpr (by rw [h0]; exact hz)
      have hz' : ¬ 10 ^ (fe.val + out.val) / mag.val = 0 := by rw [← hq]; exact hz
      refine ⟨out, q, ?_, hout, hq, hs, ?_, ?_⟩
      · simp only [upOut, hz', false_and, if_false]
      · rw [essey_v4.Unpriced.invert_floor.while_1.eq_def]
        simp only [heq, Bool.false_eq_true, if_false]
      · rw [essey_v4.Unpriced.invert_floor.aborts.while_1.eq_def]
        simp only [essey_v4.Unpriced.invert_floor.aborts.while_1_step, heq, Bool.false_eq_true, if_false]

/-- The mirror `unpriced::invert_floor(mag, fe)` for `mag > 0` and `fe ≤ 18`: it never aborts and returns
`⌊10 ^ (fe + out) / mag⌋` (possibly 0) at the same exponent `invOut fe mag` as `pyth_oracle::invert_floor`. -/
theorem u_invert_floor (mag fe : BoundedNat (2^64)) (hm : 0 < mag.val) (hfe : fe.val ≤ 18) :
    essey_v4.Unpriced.invert_floor.aborts mag fe = .NoAbort ∧
    (essey_v4.Unpriced.invert_floor mag fe).1.val = 10 ^ (fe.val + invOut fe.val mag.val) / mag.val ∧
    (essey_v4.Unpriced.invert_floor mag fe).2.val = invOut fe.val mag.val := by
  obtain ⟨hfa, hca, hpv, hpa⟩ := u_pow10_add fe fe (by omega)
  have hda : BoundedNat.div_aborts (essey_v4.Unpriced.pow10 (BoundedNat.convert (BoundedNat.add fe fe)))
      (BoundedNat.convert mag : BoundedNat (2^256)) = false :=
    (bn_div_aborts_eq_false_iff _ _).mpr (by rw [c256]; omega)
  obtain ⟨o, r, ho, hr, hrs, hv, ha⟩ := u_loop0 mag fe hm hfe fe.val fe
    (BoundedNat.div (essey_v4.Unpriced.pow10 (BoundedNat.convert (BoundedNat.add fe fe)))
      (BoundedNat.convert mag : BoundedNat (2^256))) rfl (Nat.le_refl _) (by rw [divv, hpv, c256])
  have hofe : o.val ≤ 18 := by have := downOut_le fe.val mag.val fe.val; omega
  obtain ⟨o2, r2, ho2, ho218, hr2, hr2s, hv2, ha2⟩ := u_loop1 mag fe hm hfe (18 - o.val) o r rfl hofe hr hrs
  have hinv : o2.val = invOut fe.val mag.val := by rw [ho2, ho]; rfl
  rw [hinv] at hr2
  have hcv : BoundedNat.convert_aborts (bound_to := 2^64) r2 = false :=
    (bn_convert_aborts_eq_false_iff _).mpr hr2s
  unfold essey_v4.Unpriced.invert_floor essey_v4.Unpriced.invert_floor.aborts
  simp only [hfa, hca, hpa, hda, Bool.false_eq_true, if_false, hv, ha, hv2, ha2]
  unfold essey_v4.Unpriced.invert_floor.while_1.after essey_v4.Unpriced.invert_floor.aborts.while_1.after
  simp only [hcv, Bool.false_eq_true, if_false]
  exact ⟨trivial, by rw [bn_convert_val_of_no_abort _ hcv, hr2], hinv⟩

theorem ten_pow_pos (d : Nat) : 0 < 10 ^ d := Nat.pow_pos (by decide)

/-- `scale_price(mag, from, to)` for `to ≤ from ≤ to + 77`: `⌊mag / 10 ^ (from - to)⌋`, no abort. -/
theorem p_scale_price (mag fr to : BoundedNat (2^64)) (h1 : to.val ≤ fr.val) (h2 : fr.val ≤ to.val + 77) :
    (essey_v3_oracle_pyth.Pyth_oracle.scale_price mag fr to).val = mag.val / 10 ^ (fr.val - to.val) ∧
      essey_v3_oracle_pyth.Pyth_oracle.scale_price.aborts mag fr to = .NoAbort := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.scale_price essey_v3_oracle_pyth.Pyth_oracle.scale_price.aborts
  by_cases he : fr.val = to.val
  · have heq : BoundedNat.eq fr to = true := (bn_eq_iff _ _).mpr he
    simp only [heq, if_true, essey_v3_oracle_pyth.Pyth_oracle.scale_price.aborts.cont_0, he, Nat.sub_self,
      Nat.pow_zero, Nat.div_one, and_self]
  · have heq : BoundedNat.eq fr to = false := (bn_eq_eq_false_iff _ _).mpr he
    have hsa : BoundedNat.sub_aborts fr to = false := (bn_sub_aborts_eq_false_iff_le _ _).mpr h1
    have hsv : (BoundedNat.sub fr to).val = fr.val - to.val := bn_sub_val_eq _ _
    have hca : BoundedNat.convert_aborts (bound_to := 2^8) (BoundedNat.sub fr to) = false :=
      (bn_convert_aborts_eq_false_iff _).mpr (by rw [hsv]; omega)
    have hcv : (BoundedNat.convert (BoundedNat.sub fr to) : BoundedNat (2^8)).val = fr.val - to.val := by
      rw [bn_convert_val_of_no_abort _ hca, hsv]
    obtain ⟨hpv, hpa⟩ := pow10_val (BoundedNat.convert (BoundedNat.sub fr to)) (by rw [hcv]; omega)
    rw [hcv] at hpv
    have hda : BoundedNat.div_aborts (BoundedNat.convert mag : BoundedNat (2^256))
        (essey_v3_oracle_pyth.Pyth_oracle.pow10 (BoundedNat.convert (BoundedNat.sub fr to))) = false :=
      (bn_div_aborts_eq_false_iff _ _).mpr (by
        unfold essey_v3_oracle_pyth.Pyth_oracle.pow10; rw [hpv]; exact Nat.pos_iff_ne_zero.mp (ten_pow_pos _))
    have hqv : (BoundedNat.div (BoundedNat.convert mag : BoundedNat (2^256))
        (essey_v3_oracle_pyth.Pyth_oracle.pow10 (BoundedNat.convert (BoundedNat.sub fr to)))).val =
        mag.val / 10 ^ (fr.val - to.val) := by
      rw [divv, c256]; unfold essey_v3_oracle_pyth.Pyth_oracle.pow10; rw [hpv]
    have hqa : BoundedNat.convert_aborts (bound_to := 2^64) (BoundedNat.div (BoundedNat.convert mag : BoundedNat (2^256))
        (essey_v3_oracle_pyth.Pyth_oracle.pow10 (BoundedNat.convert (BoundedNat.sub fr to)))) = false :=
      (bn_convert_aborts_eq_false_iff _).mpr (by rw [hqv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) mag.property)
    simp only [heq, hsa, hca, Bool.false_eq_true, if_false, essey_v3_oracle_pyth.Pyth_oracle.pow10.aborts,
      hpa, hda, hqa, essey_v3_oracle_pyth.Pyth_oracle.scale_price.aborts.cont_0,
      and_true]
    rw [bn_convert_val_of_no_abort _ hqa, hqv]

theorem conf_fits (c k : Nat) (hc : c < 2 ^ 64) (hk : k ≤ 36) : c * 10 ^ k + 2 ^ 128 < 2 ^ 256 := by
  have h1 : c * 10 ^ k ≤ (2 ^ 64 - 1) * 10 ^ 36 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hk)
  have h2 : (2 ^ 64 - 1) * 10 ^ 36 + 2 ^ 128 < (2 : Nat) ^ 256 := by decide
  omega

theorem sq_lt (m : Nat) (h : m < 2 ^ 64) : m * m < 2 ^ 128 := by
  have : m * m < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' h h
  have h2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
  omega

/-- `conf_ceil(conf, mag, fe, out)` for `mag > 0` and `fe + out ≤ 36`:
`min(⌈conf * 10 ^ (fe + out) / mag²⌉, u64::MAX)`, no abort. -/
theorem p_conf_ceil (conf mag fe out : BoundedNat (2^64)) (hm : 0 < mag.val) (hk : fe.val + out.val ≤ 36) :
    (essey_v3_oracle_pyth.Pyth_oracle.conf_ceil conf mag fe out).val =
      min ((conf.val * 10 ^ (fe.val + out.val) + mag.val * mag.val - 1) / (mag.val * mag.val)) (2 ^ 64 - 1) ∧
      essey_v3_oracle_pyth.Pyth_oracle.conf_ceil.aborts conf mag fe out = .NoAbort := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h1 : (1 : BoundedNat (2^256)).val = 1 := rfl
  have hcap := essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615_val
  have hcap64 := essey_v3_oracle_pyth.Pyth_oracle.large_uint_u64_18446744073709551615_val
  have hsq := sq_lt mag.val mag.property
  have hsq1 : 1 ≤ mag.val * mag.val := Nat.mul_le_mul hm hm
  unfold essey_v3_oracle_pyth.Pyth_oracle.conf_ceil essey_v3_oracle_pyth.Pyth_oracle.conf_ceil.aborts
    essey_v3_oracle_pyth.Pyth_oracle.conf_ceil.aborts.cont_0
  by_cases hc : conf.val = 0
  · have heq : BoundedNat.eq conf (0 : BoundedNat (2^64)) = true := (bn_eq_iff _ _).mpr (by rw [hc, h0])
    simp only [heq, if_true, and_true]
    rw [hc, Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    rfl
  · have heq : BoundedNat.eq conf (0 : BoundedNat (2^64)) = false := (bn_eq_eq_false_iff _ _).mpr (by rw [h0]; exact hc)
    obtain ⟨hpv, hpa⟩ := p_pow10_sum fe out (by omega)
    have hf := conf_fits conf.val (fe.val + out.val) conf.property hk
    have hma : BoundedNat.mul_aborts (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag) = false :=
      (bn_mul_aborts_eq_false_iff _ _).mpr (by rw [c256]; omega)
    have hmv : (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag)).val =
        mag.val * mag.val := by rw [bn_mul_val_of_no_abort _ _ hma, c256]
    have hca : BoundedNat.mul_aborts (BoundedNat.convert conf : BoundedNat (2^256))
        (essey_v3_oracle_pyth.Pyth_oracle.pow10_sum fe out) = false :=
      (bn_mul_aborts_eq_false_iff _ _).mpr (by rw [c256, hpv]; omega)
    have hcv : (BoundedNat.mul (BoundedNat.convert conf : BoundedNat (2^256))
        (essey_v3_oracle_pyth.Pyth_oracle.pow10_sum fe out)).val = conf.val * 10 ^ (fe.val + out.val) := by
      rw [bn_mul_val_of_no_abort _ _ hca, c256, hpv]
    have haa : BoundedNat.add_aborts (BoundedNat.mul (BoundedNat.convert conf : BoundedNat (2^256))
        (essey_v3_oracle_pyth.Pyth_oracle.pow10_sum fe out))
        (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag)) = false :=
      (bn_add_aborts_eq_false_iff _ _).mpr (by rw [hcv, hmv]; omega)
    have hav := bn_add_val_of_no_abort _ _ haa
    rw [hcv, hmv] at hav
    have hsa : BoundedNat.sub_aborts (BoundedNat.add (BoundedNat.mul (BoundedNat.convert conf : BoundedNat (2^256))
        (essey_v3_oracle_pyth.Pyth_oracle.pow10_sum fe out))
        (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag)))
        (1 : BoundedNat (2^256)) = false :=
      (bn_sub_aborts_eq_false_iff_le _ _).mpr (by rw [hav, h1]; omega)
    have hda : ∀ X : BoundedNat (2^256), BoundedNat.div_aborts X
        (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag)) = false :=
      fun X => (bn_div_aborts_eq_false_iff _ _).mpr (by rw [hmv]; omega)
    simp only [heq, Bool.false_eq_true, if_false, hma, hpa, hca, haa, hsa, hda]
    generalize hQ : BoundedNat.div (BoundedNat.sub (BoundedNat.add (BoundedNat.mul (BoundedNat.convert conf :
        BoundedNat (2^256)) (essey_v3_oracle_pyth.Pyth_oracle.pow10_sum fe out))
        (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag)))
        (1 : BoundedNat (2^256))) (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256))
        (BoundedNat.convert mag)) = Q
    have hQv : Q.val = (conf.val * 10 ^ (fe.val + out.val) + mag.val * mag.val - 1) / (mag.val * mag.val) := by
      rw [← hQ, divv, bn_sub_val_eq, hav, hmv, h1]
    by_cases hg : Q.val ≤ 18446744073709551615
    · have hgt : BoundedNat.gt Q essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615 = false :=
        (bn_gt_eq_false_iff_le _ _).mpr (by rw [hcap]; exact hg)
      have hqa : BoundedNat.convert_aborts (bound_to := 2^64) Q = false :=
        (bn_convert_aborts_eq_false_iff _).mpr (by omega)
      simp only [hgt, hqa, Bool.false_eq_true, if_false, essey_v3_oracle_pyth.Pyth_oracle.conf_ceil.aborts.cont_0.cont_0,
        and_true]
      rw [bn_convert_val_of_no_abort _ hqa]
      omega
    · have hgt : BoundedNat.gt Q essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615 = true :=
        (bn_gt_iff _ _).mpr (by rw [hcap]; omega)
      simp only [hgt, if_true, essey_v3_oracle_pyth.Pyth_oracle.conf_ceil.aborts.cont_0.cont_0, and_true]
      rw [hcap64]
      omega

/-- The mirror's `scale_price`: as `p_scale_price`. -/
theorem u_scale_price (mag fr to : BoundedNat (2^64)) (h1 : to.val ≤ fr.val) (h2 : fr.val ≤ to.val + 77) :
    (essey_v4.Unpriced.scale_price mag fr to).val = mag.val / 10 ^ (fr.val - to.val) ∧
      essey_v4.Unpriced.scale_price.aborts mag fr to = .NoAbort := by
  unfold essey_v4.Unpriced.scale_price essey_v4.Unpriced.scale_price.aborts
  by_cases he : fr.val = to.val
  · have heq : BoundedNat.eq fr to = true := (bn_eq_iff _ _).mpr he
    simp only [heq, if_true, essey_v4.Unpriced.scale_price.aborts.cont_0, he, Nat.sub_self,
      Nat.pow_zero, Nat.div_one, and_self]
  · have heq : BoundedNat.eq fr to = false := (bn_eq_eq_false_iff _ _).mpr he
    have hsa : BoundedNat.sub_aborts fr to = false := (bn_sub_aborts_eq_false_iff_le _ _).mpr h1
    have hsv : (BoundedNat.sub fr to).val = fr.val - to.val := bn_sub_val_eq _ _
    have hca : BoundedNat.convert_aborts (bound_to := 2^8) (BoundedNat.sub fr to) = false :=
      (bn_convert_aborts_eq_false_iff _).mpr (by rw [hsv]; omega)
    have hcv : (BoundedNat.convert (BoundedNat.sub fr to) : BoundedNat (2^8)).val = fr.val - to.val := by
      rw [bn_convert_val_of_no_abort _ hca, hsv]
    obtain ⟨hpv, hpa⟩ := pow10_val (BoundedNat.convert (BoundedNat.sub fr to)) (by rw [hcv]; omega)
    rw [hcv] at hpv
    have hda : BoundedNat.div_aborts (BoundedNat.convert mag : BoundedNat (2^256))
        (essey_v4.Unpriced.pow10 (BoundedNat.convert (BoundedNat.sub fr to))) = false :=
      (bn_div_aborts_eq_false_iff _ _).mpr (by
        unfold essey_v4.Unpriced.pow10; rw [hpv]; exact Nat.pos_iff_ne_zero.mp (ten_pow_pos _))
    have hqv : (BoundedNat.div (BoundedNat.convert mag : BoundedNat (2^256))
        (essey_v4.Unpriced.pow10 (BoundedNat.convert (BoundedNat.sub fr to)))).val =
        mag.val / 10 ^ (fr.val - to.val) := by
      rw [divv, c256]; unfold essey_v4.Unpriced.pow10; rw [hpv]
    have hqa : BoundedNat.convert_aborts (bound_to := 2^64) (BoundedNat.div (BoundedNat.convert mag : BoundedNat (2^256))
        (essey_v4.Unpriced.pow10 (BoundedNat.convert (BoundedNat.sub fr to)))) = false :=
      (bn_convert_aborts_eq_false_iff _).mpr (by rw [hqv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) mag.property)
    simp only [heq, hsa, hca, Bool.false_eq_true, if_false, essey_v4.Unpriced.pow10.aborts,
      hpa, hda, hqa, essey_v4.Unpriced.scale_price.aborts.cont_0,
      and_true]
    rw [bn_convert_val_of_no_abort _ hqa, hqv]

/-- The mirror's `conf_ceil`: as `p_conf_ceil`. -/
theorem u_conf_ceil (conf mag fe out : BoundedNat (2^64)) (hm : 0 < mag.val) (hk : fe.val + out.val ≤ 36) :
    (essey_v4.Unpriced.conf_ceil conf mag fe out).val =
      min ((conf.val * 10 ^ (fe.val + out.val) + mag.val * mag.val - 1) / (mag.val * mag.val)) (2 ^ 64 - 1) ∧
      essey_v4.Unpriced.conf_ceil.aborts conf mag fe out = .NoAbort := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h1 : (1 : BoundedNat (2^256)).val = 1 := rfl
  have hcap := essey_v4.Unpriced.large_uint_u256_18446744073709551615_val
  have hcap64 := essey_v4.Unpriced.large_uint_u64_18446744073709551615_val
  have hsq := sq_lt mag.val mag.property
  have hsq1 : 1 ≤ mag.val * mag.val := Nat.mul_le_mul hm hm
  unfold essey_v4.Unpriced.conf_ceil essey_v4.Unpriced.conf_ceil.aborts
    essey_v4.Unpriced.conf_ceil.aborts.cont_0
  by_cases hc : conf.val = 0
  · have heq : BoundedNat.eq conf (0 : BoundedNat (2^64)) = true := (bn_eq_iff _ _).mpr (by rw [hc, h0])
    simp only [heq, if_true, and_true]
    rw [hc, Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    rfl
  · have heq : BoundedNat.eq conf (0 : BoundedNat (2^64)) = false := (bn_eq_eq_false_iff _ _).mpr (by rw [h0]; exact hc)
    obtain ⟨hfa, hc8, hpv, hpa⟩ := u_pow10_add fe out (by omega)
    have hf := conf_fits conf.val (fe.val + out.val) conf.property hk
    have hma : BoundedNat.mul_aborts (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag) = false :=
      (bn_mul_aborts_eq_false_iff _ _).mpr (by rw [c256]; omega)
    have hmv : (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag)).val =
        mag.val * mag.val := by rw [bn_mul_val_of_no_abort _ _ hma, c256]
    have hca : BoundedNat.mul_aborts (BoundedNat.convert conf : BoundedNat (2^256))
        (essey_v4.Unpriced.pow10 (BoundedNat.convert (BoundedNat.add fe out))) = false :=
      (bn_mul_aborts_eq_false_iff _ _).mpr (by rw [c256, hpv]; omega)
    have hcv : (BoundedNat.mul (BoundedNat.convert conf : BoundedNat (2^256))
        (essey_v4.Unpriced.pow10 (BoundedNat.convert (BoundedNat.add fe out)))).val = conf.val * 10 ^ (fe.val + out.val) := by
      rw [bn_mul_val_of_no_abort _ _ hca, c256, hpv]
    have haa : BoundedNat.add_aborts (BoundedNat.mul (BoundedNat.convert conf : BoundedNat (2^256))
        (essey_v4.Unpriced.pow10 (BoundedNat.convert (BoundedNat.add fe out))))
        (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag)) = false :=
      (bn_add_aborts_eq_false_iff _ _).mpr (by rw [hcv, hmv]; omega)
    have hav := bn_add_val_of_no_abort _ _ haa
    rw [hcv, hmv] at hav
    have hsa : BoundedNat.sub_aborts (BoundedNat.add (BoundedNat.mul (BoundedNat.convert conf : BoundedNat (2^256))
        (essey_v4.Unpriced.pow10 (BoundedNat.convert (BoundedNat.add fe out))))
        (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag)))
        (1 : BoundedNat (2^256)) = false :=
      (bn_sub_aborts_eq_false_iff_le _ _).mpr (by rw [hav, h1]; omega)
    have hda : ∀ X : BoundedNat (2^256), BoundedNat.div_aborts X
        (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag)) = false :=
      fun X => (bn_div_aborts_eq_false_iff _ _).mpr (by rw [hmv]; omega)
    simp only [heq, Bool.false_eq_true, if_false, hma, hfa, hc8, hpa, hca, haa, hsa, hda]
    generalize hQ : BoundedNat.div (BoundedNat.sub (BoundedNat.add (BoundedNat.mul (BoundedNat.convert conf :
        BoundedNat (2^256)) (essey_v4.Unpriced.pow10 (BoundedNat.convert (BoundedNat.add fe out))))
        (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256)) (BoundedNat.convert mag)))
        (1 : BoundedNat (2^256))) (BoundedNat.mul (BoundedNat.convert mag : BoundedNat (2^256))
        (BoundedNat.convert mag)) = Q
    have hQv : Q.val = (conf.val * 10 ^ (fe.val + out.val) + mag.val * mag.val - 1) / (mag.val * mag.val) := by
      rw [← hQ, divv, bn_sub_val_eq, hav, hmv, h1]
    by_cases hg : Q.val ≤ 18446744073709551615
    · have hgt : BoundedNat.gt Q essey_v4.Unpriced.large_uint_u256_18446744073709551615 = false :=
        (bn_gt_eq_false_iff_le _ _).mpr (by rw [hcap]; exact hg)
      have hqa : BoundedNat.convert_aborts (bound_to := 2^64) Q = false :=
        (bn_convert_aborts_eq_false_iff _).mpr (by omega)
      simp only [hgt, hqa, Bool.false_eq_true, if_false, essey_v4.Unpriced.conf_ceil.aborts.cont_0.cont_0,
        and_true]
      rw [bn_convert_val_of_no_abort _ hqa]
      omega
    · have hgt : BoundedNat.gt Q essey_v4.Unpriced.large_uint_u256_18446744073709551615 = true :=
        (bn_gt_iff _ _).mpr (by rw [hcap]; omega)
      simp only [hgt, if_true, essey_v4.Unpriced.conf_ceil.aborts.cont_0.cont_0, and_true]
      rw [hcap64]
      omega

/-- `Accepts` of the fields a Pyth quote stores, uninverted: the spot and EMA prices, confidences and publish
times as stored, and the spot exponent. -/
def StoredAccepts (spot ema : PythProCompatible.Price.Price) (now : Nat) : Prop :=
  Accepts spot.price.negative spot.price.magnitude.val spot.conf.val spot.timestamp.val ema.price.negative
    ema.price.magnitude.val ema.conf.val ema.timestamp.val spot.expo.negative spot.expo.magnitude.val now

/-- `abort_uninverted` returns exactly when the stored quote, uninverted, passes the acceptance rule at
the clock; it then returns `price::new` of those stored fields under `PythOracleInverse`. -/
theorem abort_uninverted_returns_iff (fid : _root_.Object.ID) (spot ema : PythProCompatible.Price.Price)
    (clock : _root_.Clock.Clock) :
    essey_v3_oracle_pyth.Pyth_oracle.abort_uninverted.aborts fid spot ema clock = .NoAbort ↔
      StoredAccepts spot ema ((_root_.Clock.timestamp_ms clock).val / 1000) := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.abort_uninverted.aborts StoredAccepts
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_conf.aborts, PythProCompatible.Price.get_timestamp.aborts,
    PythProCompatible.I64.get_is_negative.aborts, p_magnitude_no_abort, p_magnitude_eq,
    PythProCompatible.Price.get_expo, PythProCompatible.Price.get_price, PythProCompatible.Price.get_conf,
    PythProCompatible.Price.get_timestamp, PythProCompatible.I64.get_is_negative]
  exact new_returns_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem abort_uninverted_value (fid : _root_.Object.ID) (spot ema : PythProCompatible.Price.Price)
    (clock : _root_.Clock.Clock)
    (h : essey_v3_oracle_pyth.Pyth_oracle.abort_uninverted.aborts fid spot ema clock = .NoAbort) :
    essey_v3_oracle_pyth.Pyth_oracle.abort_uninverted fid spot ema clock =
      { oracle := _root_.Type_name.with_original_ids (U := _root_.TyCode)
          essey_v3_oracle_pyth.Pyth_oracle.PythOracleInverse,
        feed_id := fid, spot := spot.price.magnitude, ema := ema.price.magnitude,
        expo := (BoundedNat.convert spot.expo.magnitude : BoundedNat (2^8)),
        publish_s := _root_.U64.min spot.timestamp ema.timestamp } := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.abort_uninverted.aborts at h
  unfold essey_v3_oracle_pyth.Pyth_oracle.abort_uninverted
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_conf.aborts, PythProCompatible.Price.get_timestamp.aborts,
    PythProCompatible.I64.get_is_negative.aborts, p_magnitude_no_abort, p_magnitude_eq,
    PythProCompatible.Price.get_expo, PythProCompatible.Price.get_price, PythProCompatible.Price.get_conf,
    PythProCompatible.Price.get_timestamp, PythProCompatible.I64.get_is_negative] at h ⊢
  exact new_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

theorem p_rejected_eq (px expo : PythProCompatible.I64.I64) :
    essey_v3_oracle_pyth.Pyth_oracle.rejected_forward px expo =
      (px.negative || decide (px.magnitude.val = 0) || !expo.negative || decide (18 < expo.magnitude.val)) := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  unfold essey_v3_oracle_pyth.Pyth_oracle.rejected_forward
  simp only [PythProCompatible.I64.get_is_negative, p_magnitude_eq, bn_eq_decide, bn_gt_decide_lt, h0, h18]
  cases px.negative <;> cases expo.negative <;> simp

theorem u_rejected_eq (px expo : PythProCompatible.I64.I64) :
    essey_v4.Unpriced.rejected_forward px expo =
      (px.negative || decide (px.magnitude.val = 0) || !expo.negative || decide (18 < expo.magnitude.val)) := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  unfold essey_v4.Unpriced.rejected_forward
  simp only [PythProCompatible.I64.get_is_negative, u_magnitude_eq, bn_eq_decide, bn_gt_decide_lt, h0, h18]
  cases px.negative <;> cases expo.negative <;> simp

/-- Where `rejected_forward` is false: a positive price at a negative exponent of at most 18. -/
theorem rejected_false {px expo : PythProCompatible.I64.I64}
    (h : (px.negative || decide (px.magnitude.val = 0) || !expo.negative || decide (18 < expo.magnitude.val)) =
      false) :
    px.negative = false ∧ 0 < px.magnitude.val ∧ expo.negative = true ∧ expo.magnitude.val ≤ 18 := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, by omega, by simpa using h3, by omega⟩

/-- The narrowness of an inverted leg gives the narrowness of the stored leg: with `s = ⌊P / m⌋` and
`c = min(⌈conf * P / m²⌉, u64::MAX)`, `c * 100 ≤ s` forces `conf * 100 ≤ m`. -/
theorem narrow_back (conf m P s c : Nat) (hm : 0 < m) (hP : 0 < P) (hs : s = P / m)
    (hc : c = min ((conf * P + m * m - 1) / (m * m)) (2 ^ 64 - 1)) (hs64 : s < 2 ^ 64) (hn : c * 100 ≤ s) :
    conf * 100 ≤ m := by
  have hmm : 0 < m * m := Nat.mul_pos hm hm
  have hce : c = (conf * P + m * m - 1) / (m * m) := by omega
  have h1 : conf * P ≤ c * (m * m) := by rw [hce]; exact (ceil_least (conf * P) (m * m) hmm).1
  have h2 : s * m ≤ P := by rw [hs]; exact Nat.div_mul_le_self P m
  have h3 : conf * 100 * P ≤ m * P := by
    calc conf * 100 * P = conf * P * 100 := by rw [Nat.mul_right_comm]
      _ ≤ c * (m * m) * 100 := Nat.mul_le_mul_right _ h1
      _ = c * 100 * (m * m) := by rw [Nat.mul_right_comm]
      _ ≤ s * (m * m) := Nat.mul_le_mul_right _ hn
      _ = s * m * m := by rw [Nat.mul_assoc]
      _ ≤ P * m := Nat.mul_le_mul_right _ h2
      _ = m * P := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right h3 hP

theorem floor_scale (fe os x mag : Nat) (hx : x ≤ os) :
    10 ^ (fe + os) / mag / 10 ^ (os - x) = 10 ^ (fe + x) / mag := by
  have h : fe + os - (os - x) = fe + x := by omega
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul, Nat.pow_div (by omega) (by decide), h]

theorem quot_mono (fe mag : Nat) {a b : Nat} (h : a ≤ b) : 10 ^ (fe + a) / mag ≤ 10 ^ (fe + b) / mag :=
  Nat.div_le_div_right (Nat.pow_le_pow_right (by decide) (by omega))

/-- The common exponent `from_prices_inverse` rewrites both legs into: the smaller of the two `invert_floor`
exponents. -/
def invX (spot ema : PythProCompatible.Price.Price) : Nat :=
  min (invOut spot.expo.magnitude.val spot.price.magnitude.val) (invOut ema.expo.magnitude.val ema.price.magnitude.val)

/-- One inverted leg at exponent `x`: `⌊10 ^ (fe + x) / mag⌋`. -/
def invQ (p : PythProCompatible.Price.Price) (x : Nat) : Nat :=
  10 ^ (p.expo.magnitude.val + x) / p.price.magnitude.val

/-- One inverted confidence at exponent `x`: `min(⌈conf * 10 ^ (fe + x) / mag²⌉, u64::MAX)`. -/
def invC (p : PythProCompatible.Price.Price) (x : Nat) : Nat :=
  min ((p.conf.val * 10 ^ (p.expo.magnitude.val + x) + p.price.magnitude.val * p.price.magnitude.val - 1) /
    (p.price.magnitude.val * p.price.magnitude.val)) (2 ^ 64 - 1)

/-- `Accepts` of what `from_prices_inverse` passes to `price::new` on its inverted path. -/
def InverseAccepts (spot ema : PythProCompatible.Price.Price) (now : Nat) : Prop :=
  Accepts false (invQ spot (invX spot ema)) (invC spot (invX spot ema)) spot.timestamp.val false
    (invQ ema (invX spot ema)) (invC ema (invX spot ema)) ema.timestamp.val true (invX spot ema) now

/-- The reading `from_prices_inverse` returns on its inverted path, field by field. -/
def InverseReading (r : essey_v3_market.Price.Reading) (fid : _root_.Object.ID)
    (spot ema : PythProCompatible.Price.Price) : Prop :=
  r.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) essey_v3_oracle_pyth.Pyth_oracle.PythOracleInverse ∧
  r.feed_id = fid ∧ r.spot.val = invQ spot (invX spot ema) ∧ r.ema.val = invQ ema (invX spot ema) ∧
  r.expo.val = invX spot ema ∧ r.publish_s = _root_.U64.min spot.timestamp ema.timestamp

/-- The inverted path of `from_prices_inverse` (both `rejected_forward` false): it returns exactly when the inverted
quote passes the acceptance rule, and then returns that inverted quote under `PythOracleInverse`. -/
theorem p_inverted (fid : _root_.Object.ID) (spot ema : PythProCompatible.Price.Price) (clock : _root_.Clock.Clock)
    (hs : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo = false)
    (he : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo = false) :
    (essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts.cont_0.cont_0 fid spot.price ema.price spot
        spot.expo ema.expo ema clock = .NoAbort ↔
      InverseAccepts spot ema ((_root_.Clock.timestamp_ms clock).val / 1000)) ∧
    (InverseAccepts spot ema ((_root_.Clock.timestamp_ms clock).val / 1000) →
      InverseReading (essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.cont_0 fid spot.price ema.price spot
        spot.expo ema.expo ema clock) fid spot ema) := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  obtain ⟨_, hsm, _, hsf⟩ := rejected_false (by rw [← p_rejected_eq]; exact hs)
  obtain ⟨_, hem, _, hef⟩ := rejected_false (by rw [← p_rejected_eq]; exact he)
  obtain ⟨hso, hsq, hsiff, hs45, hsval⟩ := p_invert_floor spot.price.magnitude spot.expo.magnitude hsm hsf
  obtain ⟨heo, heq, heiff, he45, heval⟩ := p_invert_floor ema.price.magnitude ema.expo.magnitude hem hef
  have hxs : invX spot ema ≤ invOut spot.expo.magnitude.val spot.price.magnitude.val := Nat.min_le_left _ _
  have hxe : invX spot ema ≤ invOut ema.expo.magnitude.val ema.price.magnitude.val := Nat.min_le_right _ _
  unfold essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts.cont_0.cont_0
    essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts.cont_0.cont_0.cont_0
    essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.cont_0
  simp only [p_magnitude_no_abort, p_magnitude_eq, PythProCompatible.Price.get_conf.aborts,
    PythProCompatible.Price.get_timestamp.aborts, PythProCompatible.Price.get_conf,
    PythProCompatible.Price.get_timestamp]
  by_cases hsz : 10 ^ (spot.expo.magnitude.val + invOut spot.expo.magnitude.val spot.price.magnitude.val) /
      spot.price.magnitude.val = 0
  · have hz : invQ spot (invX spot ema) = 0 := by
      have := quot_mono spot.expo.magnitude.val spot.price.magnitude.val hxs
      unfold invQ; rw [hsz] at this; exact Nat.le_zero.mp this
    refine ⟨?_, ?_⟩
    · rw [hs45 hsz]
      simp only [reduceCtorEq, false_iff]
      intro ha; exact absurd ha.2.1 (by rw [hz]; exact Nat.lt_irrefl 0)
    · intro ha; exact absurd ha.2.1 (by rw [hz]; exact Nat.lt_irrefl 0)
  by_cases hez : 10 ^ (ema.expo.magnitude.val + invOut ema.expo.magnitude.val ema.price.magnitude.val) /
      ema.price.magnitude.val = 0
  · have hz : invQ ema (invX spot ema) = 0 := by
      have := quot_mono ema.expo.magnitude.val ema.price.magnitude.val hxe
      unfold invQ; rw [hez] at this; exact Nat.le_zero.mp this
    have hsna := hsiff.mpr (Nat.pos_of_ne_zero hsz)
    refine ⟨?_, ?_⟩
    · rw [hsna, he45 hez]
      simp only [reduceCtorEq, false_iff]
      intro ha; exact absurd ha.2.2.2.1 (by rw [hz]; exact Nat.lt_irrefl 0)
    · intro ha; exact absurd ha.2.2.2.1 (by rw [hz]; exact Nat.lt_irrefl 0)
  have hsna := hsiff.mpr (Nat.pos_of_ne_zero hsz)
  have hena := heiff.mpr (Nat.pos_of_ne_zero hez)
  obtain ⟨hsv1, hsv2⟩ := hsval (Nat.pos_of_ne_zero hsz)
  obtain ⟨hev1, hev2⟩ := heval (Nat.pos_of_ne_zero hez)
  rcases hi1 : essey_v3_oracle_pyth.Pyth_oracle.invert_floor spot.price.magnitude spot.expo.magnitude with ⟨sq, so⟩
  rcases hi2 : essey_v3_oracle_pyth.Pyth_oracle.invert_floor ema.price.magnitude ema.expo.magnitude with ⟨eq, eo⟩
  rw [hi1] at hsv1 hsv2
  rw [hi2] at hev1 hev2
  simp only at hsv1 hsv2 hev1 hev2
  simp only [hsna, hena]
  generalize hX : (if BoundedNat.lt so eo = true then so else eo) = X
  have hXv : X.val = invX spot ema := by
    rw [← hX]; unfold invX; rw [← hsv2, ← hev2]
    by_cases hl : so.val < eo.val
    · simp only [(bn_lt_iff so eo).mpr hl, if_true]; omega
    · simp only [(bn_lt_eq_false_iff_le so eo).mpr (by omega), Bool.false_eq_true, if_false]; omega
  obtain ⟨hssv, hssa⟩ := p_scale_price sq so X (by rw [hXv, hsv2]; exact hxs) (by rw [hsv2]; omega)
  obtain ⟨hesv, hesa⟩ := p_scale_price eq eo X (by rw [hXv, hev2]; exact hxe) (by rw [hev2]; omega)
  have hssv' : (essey_v3_oracle_pyth.Pyth_oracle.scale_price sq so X).val = invQ spot (invX spot ema) := by
    rw [hssv, hsv1, hsv2, hXv, floor_scale _ _ _ _ hxs]; rfl
  have hesv' : (essey_v3_oracle_pyth.Pyth_oracle.scale_price eq eo X).val = invQ ema (invX spot ema) := by
    rw [hesv, hev1, hev2, hXv, floor_scale _ _ _ _ hxe]; rfl
  obtain ⟨hscv, hsca⟩ := p_conf_ceil spot.conf spot.price.magnitude spot.expo.magnitude X hsm (by omega)
  obtain ⟨hecv, heca⟩ := p_conf_ceil ema.conf ema.price.magnitude ema.expo.magnitude X hem (by omega)
  simp only [hssa, hesa, hsca, heca]
  have hpos : (if BoundedNat.gt (essey_v3_oracle_pyth.Pyth_oracle.scale_price sq so X) (0 : BoundedNat (2^64)) = true
      then BoundedNat.gt (essey_v3_oracle_pyth.Pyth_oracle.scale_price eq eo X) (0 : BoundedNat (2^64)) else false) =
      decide (0 < invQ spot (invX spot ema) ∧ 0 < invQ ema (invX spot ema)) := by
    rw [bn_gt_decide_lt, bn_gt_decide_lt, h0, hssv', hesv']
    by_cases h1 : 0 < invQ spot (invX spot ema) <;> simp [h1]
  have hiff := new_returns_iff _ ({ dummy_field := false } : essey_v3_oracle_pyth.Pyth_oracle.PythOracleInverse) fid false
    (essey_v3_oracle_pyth.Pyth_oracle.scale_price sq so X)
    (essey_v3_oracle_pyth.Pyth_oracle.conf_ceil spot.conf spot.price.magnitude spot.expo.magnitude X)
    spot.timestamp false (essey_v3_oracle_pyth.Pyth_oracle.scale_price eq eo X)
    (essey_v3_oracle_pyth.Pyth_oracle.conf_ceil ema.conf ema.price.magnitude ema.expo.magnitude X)
    ema.timestamp true X clock
  rw [hssv', hesv', hscv, hecv, hXv] at hiff
  have hacc : InverseAccepts spot ema ((_root_.Clock.timestamp_ms clock).val / 1000) ↔
      Accepts false (invQ spot (invX spot ema)) (min ((spot.conf.val * 10 ^ (spot.expo.magnitude.val + invX spot ema) +
        spot.price.magnitude.val * spot.price.magnitude.val - 1) / (spot.price.magnitude.val * spot.price.magnitude.val))
        (2 ^ 64 - 1)) spot.timestamp.val false (invQ ema (invX spot ema))
        (min ((ema.conf.val * 10 ^ (ema.expo.magnitude.val + invX spot ema) +
        ema.price.magnitude.val * ema.price.magnitude.val - 1) / (ema.price.magnitude.val * ema.price.magnitude.val))
        (2 ^ 64 - 1)) ema.timestamp.val true (invX spot ema) ((_root_.Clock.timestamp_ms clock).val / 1000) :=
    Iff.rfl
  refine ⟨?_, ?_⟩
  · rw [hacc, ← hiff]
    by_cases hp : 0 < invQ spot (invX spot ema) ∧ 0 < invQ ema (invX spot ema)
    · rw [if_pos (by rw [hpos]; simp [hp])]
    · rw [if_neg (by rw [hpos]; simp [hp])]
      simp only [reduceCtorEq, false_iff]
      intro hn
      exact hp ⟨(hiff.mp hn).2.1, (hiff.mp hn).2.2.2.1⟩
  · intro ha
    have hn := hiff.mpr ((hacc.mp ha))
    rw [if_pos (by rw [hpos]; simp [ha.2.1, ha.2.2.2.1]), new_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn]
    refine ⟨rfl, rfl, hssv', hesv', ?_, rfl⟩
    show (BoundedNat.convert X : BoundedNat (2^8)).val = invX spot ema
    rw [BoundedNat.convert_val_of_lt _ (by rw [hXv]; omega), hXv]

theorem inv_q_fits (p : PythProCompatible.Price.Price) (x : Nat) (hm : 0 < p.price.magnitude.val)
    (hf : p.expo.magnitude.val ≤ 18) (hx : x ≤ invOut p.expo.magnitude.val p.price.magnitude.val) :
    invQ p x < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (quot_mono _ _ hx) (p_invert_floor p.price.magnitude p.expo.magnitude hm hf).2.1

/-- The inverted path at the stored quote: where the inverted quote passes the acceptance rule, so does
the stored quote uninverted (positive prices at a negative exponent of at most 18, both publish times fresh, both
stored confidences within 100 bps). -/
theorem stored_of_inverse (spot ema : PythProCompatible.Price.Price) (now : Nat)
    (hs : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo = false)
    (he : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo = false)
    (h : InverseAccepts spot ema now) : StoredAccepts spot ema now := by
  obtain ⟨hsn, hsm, hse, hsf⟩ := rejected_false (by rw [← p_rejected_eq]; exact hs)
  obtain ⟨hen, hem, _, hef⟩ := rejected_false (by rw [← p_rejected_eq]; exact he)
  obtain ⟨_, _, _, _, _, _, hfs, hfe, hns, hne⟩ := h
  have hxs : invX spot ema ≤ invOut spot.expo.magnitude.val spot.price.magnitude.val := Nat.min_le_left _ _
  have hxe : invX spot ema ≤ invOut ema.expo.magnitude.val ema.price.magnitude.val := Nat.min_le_right _ _
  refine ⟨hsn, hsm, hen, hem, hse, hsf, hfs, hfe, ?_, ?_⟩
  · exact narrow_back spot.conf.val spot.price.magnitude.val _ _ _ hsm (ten_pow_pos _) rfl rfl
      (inv_q_fits spot _ hsm hsf hxs) hns
  · exact narrow_back ema.conf.val ema.price.magnitude.val _ _ _ hem (ten_pow_pos _) rfl rfl
      (inv_q_fits ema _ hem hef hxe) hne

/-- `pyth_oracle::from_prices_inverse`: where it returns, the stored quote passes the acceptance rule
at the clock (fresh and narrow), and the result is one of exactly two readings under `PythOracleInverse` on
`feed_id`: the inverted quote (both legs at a negative exponent of at most 18; the inverted quote itself passes
the rule), or, through `abort_uninverted`, the stored quote uninverted, which happens only when the EMA exponent
is non-negative or below -18. -/
theorem from_prices_inverse_concrete (fid : _root_.Object.ID) (spot ema : PythProCompatible.Price.Price)
    (clock : _root_.Clock.Clock)
    (h : essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts fid spot ema clock = .NoAbort) :
    StoredAccepts spot ema ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
    ((essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo = false ∧
        essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo = false ∧
        InverseAccepts spot ema ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
        InverseReading (essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse fid spot ema clock) fid spot ema) ∨
      ((ema.expo.negative = false ∨ 18 < ema.expo.magnitude.val) ∧
        essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse fid spot ema clock =
          { oracle := _root_.Type_name.with_original_ids (U := _root_.TyCode)
              essey_v3_oracle_pyth.Pyth_oracle.PythOracleInverse,
            feed_id := fid, spot := spot.price.magnitude, ema := ema.price.magnitude,
            expo := (BoundedNat.convert spot.expo.magnitude : BoundedNat (2^8)),
            publish_s := _root_.U64.min spot.timestamp ema.timestamp })) := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts
    essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts.cont_0 at h
  unfold essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_expo, PythProCompatible.Price.get_price, p_rejected_forward_no_abort] at h ⊢
  cases hr1 : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo <;>
    cases hr2 : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo <;>
    simp only [hr1, hr2, if_true, if_false, Bool.false_eq_true] at h ⊢
  · obtain ⟨hiff, hval⟩ := p_inverted fid spot ema clock hr1 hr2
    have ha := hiff.mp h
    exact ⟨stored_of_inverse spot ema _ hr1 hr2 ha, Or.inl ⟨by simp, by simp, ha, hval ha⟩⟩
  all_goals
    have hst := (abort_uninverted_returns_iff fid spot ema clock).mp h
    refine ⟨hst, Or.inr ⟨?_, abort_uninverted_value fid spot ema clock h⟩⟩
    obtain ⟨hsn, hsm, hen, hem, hse, hsf, _⟩ := hst
    have hsr : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo = false := by
      rw [p_rejected_eq, hsn, hse]; simp; omega
    cases hx : ema.expo.negative
    · exact Or.inl rfl
    · refine Or.inr (Nat.lt_of_not_le fun hc => ?_)
      have her : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo = false := by
        rw [p_rejected_eq, hen, hx]; simp; omega
      simp_all

theorem fpi_aborts_uninverted (fid : _root_.Object.ID) (spot ema : PythProCompatible.Price.Price)
    (clock : _root_.Clock.Clock)
    (h : (essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo ||
      essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo) = true) :
    essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts fid spot ema clock =
      essey_v3_oracle_pyth.Pyth_oracle.abort_uninverted.aborts fid spot ema clock := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts
    essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts.cont_0
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_expo, PythProCompatible.Price.get_price, p_rejected_forward_no_abort]
  cases hr1 : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo <;>
    cases hr2 : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo <;>
    simp only [hr1, hr2, Bool.or_false, Bool.or_true, Bool.false_eq_true] at h <;> simp

/-- Exactly when `from_prices_inverse` returns through `abort_uninverted` (pyth_oracle.move:134-136): the
stored quote, uninverted, passes the acceptance rule and the EMA exponent is non-negative or below -18. The spot
exponent is checked by `price::new`; the EMA exponent is not, so such a quote leaves the reader as an uninverted
reading under the `PythOracleInverse` witness (`abort_uninverted_value`). -/
theorem uninverted_path_iff (fid : _root_.Object.ID) (spot ema : PythProCompatible.Price.Price)
    (clock : _root_.Clock.Clock) :
    ((essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo ||
        essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo) = true ∧
      essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts fid spot ema clock = .NoAbort) ↔
    (StoredAccepts spot ema ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
      (ema.expo.negative = false ∨ 18 < ema.expo.magnitude.val)) := by
  constructor
  · rintro ⟨hr, h⟩
    rw [fpi_aborts_uninverted fid spot ema clock hr] at h
    have hst := (abort_uninverted_returns_iff fid spot ema clock).mp h
    refine ⟨hst, ?_⟩
    obtain ⟨hsn, hsm, hen, hem, hse, hsf, _⟩ := hst
    have hsr : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo = false := by
      rw [p_rejected_eq, hsn, hse]; simp; omega
    rw [hsr, Bool.false_or] at hr
    cases hx : ema.expo.negative
    · exact Or.inl rfl
    · refine Or.inr (Nat.lt_of_not_le fun hc => ?_)
      have her : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo = false := by
        rw [p_rejected_eq, hen, hx]; simp; omega
      rw [her] at hr; cases hr
  · rintro ⟨hst, hx⟩
    have hen := hst.2.2.1
    have hr : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo = true := by
      rw [p_rejected_eq]
      rcases hx with hx | hx
      · rw [hx]; simp
      · simp; omega
    have hr' : (essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo ||
        essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo) = true := by rw [hr, Bool.or_true]
    exact ⟨hr', by rw [fpi_aborts_uninverted fid spot ema clock hr']; exact (abort_uninverted_returns_iff _ _ _ _).mpr hst⟩

theorem read_inverse_unfold (obj : _root_.PythProCompatible.Price_info.PriceInfoObject) (clock : _root_.Clock.Clock) :
    essey_v3_oracle_pyth.Pyth_oracle.read_inverse.aborts obj clock =
      essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts
        (_root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj) (stored_spot obj) (stored_ema obj)
        clock ∧
    essey_v3_oracle_pyth.Pyth_oracle.read_inverse obj clock =
      essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse
        (_root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj) (stored_spot obj) (stored_ema obj)
        clock := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.read_inverse.aborts essey_v3_oracle_pyth.Pyth_oracle.read_inverse
  simp only [PythProCompatible.Price_info.get_price_info_from_price_info_object.aborts,
    PythProCompatible.Price_info.get_price_feed.aborts, PythProCompatible.Price_feed.get_price.aborts,
    PythProCompatible.Price_feed.get_ema_price.aborts]
  exact ⟨rfl, rfl⟩

/-- `pyth_oracle::read_inverse`: where it returns, the
object's stored quote is fresh and narrow at the clock (`StoredAccepts`), and the reading is either the inverted
quote of the stored fields (which itself passes the rule) or, when the stored EMA exponent is non-negative or
below -18, the stored quote uninverted; both under `PythOracleInverse` and the object's id. -/
theorem read_inverse_concrete (obj : _root_.PythProCompatible.Price_info.PriceInfoObject) (clock : _root_.Clock.Clock)
    (h : essey_v3_oracle_pyth.Pyth_oracle.read_inverse.aborts obj clock = .NoAbort) :
    StoredAccepts (stored_spot obj) (stored_ema obj) ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
    ((InverseAccepts (stored_spot obj) (stored_ema obj) ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
        InverseReading (essey_v3_oracle_pyth.Pyth_oracle.read_inverse obj clock)
          (_root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj) (stored_spot obj)
          (stored_ema obj)) ∨
      (((stored_ema obj).expo.negative = false ∨ 18 < (stored_ema obj).expo.magnitude.val) ∧
        essey_v3_oracle_pyth.Pyth_oracle.read_inverse obj clock =
          { oracle := _root_.Type_name.with_original_ids (U := _root_.TyCode)
              essey_v3_oracle_pyth.Pyth_oracle.PythOracleInverse,
            feed_id := _root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj,
            spot := (stored_spot obj).price.magnitude, ema := (stored_ema obj).price.magnitude,
            expo := (BoundedNat.convert (stored_spot obj).expo.magnitude : BoundedNat (2^8)),
            publish_s := _root_.U64.min (stored_spot obj).timestamp (stored_ema obj).timestamp })) := by
  obtain ⟨ha, hv⟩ := read_inverse_unfold obj clock
  rw [ha] at h
  rw [hv]
  obtain ⟨hst, hc⟩ := from_prices_inverse_concrete _ _ _ _ h
  refine ⟨hst, ?_⟩
  rcases hc with ⟨_, _, hacc, hr⟩ | hu
  · exact Or.inl ⟨hacc, hr⟩
  · exact Or.inr hu

/-- Where `pyth_oracle::read_inverse` returns, its reading carries the `PythOracleInverse` witness type and the
object's id. -/
theorem read_inverse_stamp (obj : _root_.PythProCompatible.Price_info.PriceInfoObject)
    (clock : _root_.Clock.Clock)
    (h : essey_v3_oracle_pyth.Pyth_oracle.read_inverse.aborts obj clock = .NoAbort) :
    (essey_v3_oracle_pyth.Pyth_oracle.read_inverse obj clock).oracle =
        _root_.Type_name.with_original_ids (U := _root_.TyCode)
          essey_v3_oracle_pyth.Pyth_oracle.PythOracleInverse ∧
      (essey_v3_oracle_pyth.Pyth_oracle.read_inverse obj clock).feed_id =
        _root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj := by
  rcases (read_inverse_concrete obj clock h).2 with ⟨_, ho, hf, _⟩ | ⟨_, hv⟩
  · exact ⟨ho, hf⟩
  · rw [hv]; exact ⟨rfl, rfl⟩

theorem fpi_aborts_inverted (fid : _root_.Object.ID) (spot ema : PythProCompatible.Price.Price)
    (clock : _root_.Clock.Clock)
    (hs : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo = false)
    (he : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo = false) :
    essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts fid spot ema clock =
      essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts.cont_0.cont_0 fid spot.price ema.price spot
        spot.expo ema.expo ema clock := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts
    essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts.cont_0
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_expo, PythProCompatible.Price.get_price, p_rejected_forward_no_abort, hs, he,
    Bool.false_eq_true, if_false]

theorem rejected_same (px expo : PythProCompatible.I64.I64) :
    essey_v4.Unpriced.rejected_forward px expo = essey_v3_oracle_pyth.Pyth_oracle.rejected_forward px expo := by
  rw [u_rejected_eq, p_rejected_eq]

theorem quote_refused_stored (spot ema : PythProCompatible.Price.Price) (clock : _root_.Clock.Clock) :
    (essey_v4.Unpriced.quote_refused spot ema ema.price.magnitude ema.conf clock = true ↔
      ¬ StoredAccepts spot ema ((_root_.Clock.timestamp_ms clock).val / 1000)) ∧
    essey_v4.Unpriced.quote_refused.aborts spot ema ema.price.magnitude ema.conf clock = .NoAbort := by
  unfold essey_v4.Unpriced.quote_refused essey_v4.Unpriced.quote_refused.aborts StoredAccepts
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_conf.aborts, PythProCompatible.Price.get_timestamp.aborts,
    PythProCompatible.I64.get_is_negative.aborts, u_magnitude_no_abort, u_magnitude_eq,
    PythProCompatible.Price.get_expo, PythProCompatible.Price.get_price, PythProCompatible.Price.get_conf,
    PythProCompatible.Price.get_timestamp, PythProCompatible.I64.get_is_negative, refused_no_abort, and_true]
  exact refused_iff _ _ _ _ _ _ _ _ _ _ _

/-- The mirror `unpriced::inverse_refused` on a quote `rejected_forward` refuses: it is `quote_refused` of the
stored quote, true exactly when the stored quote fails the rule, and it does not abort. -/
theorem u_uninverted (spot ema : PythProCompatible.Price.Price) (clock : _root_.Clock.Clock)
    (h : (essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo ||
      essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo) = true) :
    (essey_v4.Unpriced.inverse_refused spot ema clock = true ↔
      ¬ StoredAccepts spot ema ((_root_.Clock.timestamp_ms clock).val / 1000)) ∧
    essey_v4.Unpriced.inverse_refused.aborts spot ema clock = .NoAbort := by
  obtain ⟨hq, hqa⟩ := quote_refused_stored spot ema clock
  unfold essey_v4.Unpriced.inverse_refused essey_v4.Unpriced.inverse_refused.aborts
    essey_v4.Unpriced.inverse_refused.aborts.cont_0
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_conf.aborts, PythProCompatible.Price.get_expo, PythProCompatible.Price.get_price,
    PythProCompatible.Price.get_conf, u_rejected_forward_no_abort, u_magnitude_no_abort, u_magnitude_eq,
    rejected_same]
  cases hr1 : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo <;>
    cases hr2 : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo <;>
    simp only [hr1, hr2, Bool.or_false, Bool.or_true, Bool.false_eq_true] at h <;>
    simp only [if_true, if_false, Bool.false_eq_true, hqa, and_true] <;> exact hq

/-- The mirror `unpriced::inverse_refused` on a quote both `rejected_forward` checks pass: it never aborts, and
it is true exactly when the inverted quote fails the rule. Its own `invert_floor` keeps a zero quotient instead of
aborting 45_501, and `refused` then refuses it as non-positive. -/
theorem u_inverted (spot ema : PythProCompatible.Price.Price) (clock : _root_.Clock.Clock)
    (hs : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo = false)
    (he : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo = false) :
    (essey_v4.Unpriced.inverse_refused spot ema clock = true ↔
      ¬ InverseAccepts spot ema ((_root_.Clock.timestamp_ms clock).val / 1000)) ∧
    essey_v4.Unpriced.inverse_refused.aborts spot ema clock = .NoAbort := by
  obtain ⟨_, hsm, _, hsf⟩ := rejected_false (by rw [← p_rejected_eq]; exact hs)
  obtain ⟨_, hem, _, hef⟩ := rejected_false (by rw [← p_rejected_eq]; exact he)
  obtain ⟨hsa, hsv1, hsv2⟩ := u_invert_floor spot.price.magnitude spot.expo.magnitude hsm hsf
  obtain ⟨hea, hev1, hev2⟩ := u_invert_floor ema.price.magnitude ema.expo.magnitude hem hef
  have hso := (p_invert_floor spot.price.magnitude spot.expo.magnitude hsm hsf).1
  have heo := (p_invert_floor ema.price.magnitude ema.expo.magnitude hem hef).1
  have hxs : invX spot ema ≤ invOut spot.expo.magnitude.val spot.price.magnitude.val := Nat.min_le_left _ _
  have hxe : invX spot ema ≤ invOut ema.expo.magnitude.val ema.price.magnitude.val := Nat.min_le_right _ _
  unfold essey_v4.Unpriced.inverse_refused essey_v4.Unpriced.inverse_refused.aborts
    essey_v4.Unpriced.inverse_refused.aborts.cont_0 essey_v4.Unpriced.inverse_refused.aborts.cont_0.cont_0
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_conf.aborts, PythProCompatible.Price.get_timestamp.aborts,
    PythProCompatible.Price.get_expo, PythProCompatible.Price.get_price, PythProCompatible.Price.get_conf,
    PythProCompatible.Price.get_timestamp, u_rejected_forward_no_abort, u_magnitude_no_abort, u_magnitude_eq,
    rejected_same, hs, he, Bool.false_eq_true, if_false, hsa, hea, _root_.U64.min.aborts]
  rcases hi1 : essey_v4.Unpriced.invert_floor spot.price.magnitude spot.expo.magnitude with ⟨sq, so⟩
  rcases hi2 : essey_v4.Unpriced.invert_floor ema.price.magnitude ema.expo.magnitude with ⟨eq, eo⟩
  rw [hi1] at hsv1 hsv2
  rw [hi2] at hev1 hev2
  simp only at hsv1 hsv2 hev1 hev2 ⊢
  have hXv : (_root_.U64.min so eo).val = invX spot ema := by rw [min_val, hsv2, hev2]; rfl
  obtain ⟨hssv, hssa⟩ := u_scale_price sq so (_root_.U64.min so eo) (by rw [hXv, hsv2]; exact hxs)
    (by rw [hsv2]; omega)
  obtain ⟨hesv, hesa⟩ := u_scale_price eq eo (_root_.U64.min so eo) (by rw [hXv, hev2]; exact hxe)
    (by rw [hev2]; omega)
  rw [hXv, hsv1, hsv2, floor_scale _ _ _ _ hxs] at hssv
  rw [hXv, hev1, hev2, floor_scale _ _ _ _ hxe] at hesv
  obtain ⟨hscv, hsca⟩ := u_conf_ceil spot.conf spot.price.magnitude spot.expo.magnitude (_root_.U64.min so eo) hsm
    (by rw [hXv]; omega)
  obtain ⟨hecv, heca⟩ := u_conf_ceil ema.conf ema.price.magnitude ema.expo.magnitude (_root_.U64.min so eo) hem
    (by rw [hXv]; omega)
  rw [hXv] at hscv hecv
  simp only [hssa, hesa, hsca, heca, refused_no_abort, and_true]
  rw [refused_iff, hssv, hesv, hscv, hecv, hXv]
  rfl

/-- The inverse mirror: `unpriced::inverse_refused` (unpriced.move:112-137) never aborts, and it is true
exactly when `pyth_oracle::from_prices_inverse` (pyth_oracle.move:129-158) would abort on the same two prices and
clock. -/
theorem inverse_mirror (fid : _root_.Object.ID) (spot ema : PythProCompatible.Price.Price)
    (clock : _root_.Clock.Clock) :
    essey_v4.Unpriced.inverse_refused.aborts spot ema clock = .NoAbort ∧
    (essey_v4.Unpriced.inverse_refused spot ema clock = true ↔
      essey_v3_oracle_pyth.Pyth_oracle.from_prices_inverse.aborts fid spot ema clock ≠ .NoAbort) := by
  cases hr : (essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo ||
      essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo)
  · have hs : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo = false := by
      revert hr; cases essey_v3_oracle_pyth.Pyth_oracle.rejected_forward spot.price spot.expo <;> simp
    have he : essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo = false := by
      revert hr; cases essey_v3_oracle_pyth.Pyth_oracle.rejected_forward ema.price ema.expo <;> simp
    obtain ⟨hu, hua⟩ := u_inverted spot ema clock hs he
    refine ⟨hua, ?_⟩
    rw [hu, fpi_aborts_inverted fid spot ema clock hs he]
    exact not_congr (p_inverted fid spot ema clock hs he).1.symm
  · obtain ⟨hu, hua⟩ := u_uninverted spot ema clock hr
    refine ⟨hua, ?_⟩
    rw [hu, fpi_aborts_uninverted fid spot ema clock hr]
    exact not_congr (abort_uninverted_returns_iff fid spot ema clock).symm

theorem quote_refused_no_abort (spot ema : PythProCompatible.Price.Price) (a b : BoundedNat (2^64))
    (clock : _root_.Clock.Clock) : essey_v4.Unpriced.quote_refused.aborts spot ema a b clock = .NoAbort := by
  unfold essey_v4.Unpriced.quote_refused.aborts
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_conf.aborts, PythProCompatible.Price.get_timestamp.aborts,
    PythProCompatible.I64.get_is_negative.aborts, u_magnitude_no_abort, refused_no_abort]

/-- The mirror `unpriced::align_to_expo` never aborts: a gap over 18 returns `fits = false` before `pow10`, a
product over the cap returns `fits = false` before the casts, and a quotient never exceeds its u64 numerator. -/
theorem u_align_no_abort (m c f t : BoundedNat (2^64)) :
    essey_v4.Unpriced.align_to_expo.aborts m c f t = .NoAbort := by
  have h1 : (1 : BoundedNat (2^256)).val = 1 := rfl
  have h18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  have hcap := essey_v4.Unpriced.large_uint_u256_18446744073709551615_val
  have hd : ∀ d : BoundedNat (2^64), essey_v4.Unpriced.align_to_expo.aborts.cont_0.cont_0 m c f t d = .NoAbort := by
    intro d
    unfold essey_v4.Unpriced.align_to_expo.aborts.cont_0.cont_0
      essey_v4.Unpriced.align_to_expo.aborts.cont_0.cont_0.cont_0
      essey_v4.Unpriced.align_to_expo.aborts.cont_0.cont_0.cont_0.cont_1
      essey_v4.Unpriced.align_to_expo.aborts.cont_0.cont_0.cont_0.cont_0
    by_cases hg : d.val ≤ 18
    · have hgt : BoundedNat.gt d (18 : BoundedNat (2^64)) = false := (bn_gt_eq_false_iff_le _ _).mpr hg
      have hca : BoundedNat.convert_aborts (bound_to := 2^8) d = false :=
        (bn_convert_aborts_eq_false_iff _).mpr (by omega)
      have hcv : (BoundedNat.convert d : BoundedNat (2^8)).val = d.val := bn_convert_val_of_no_abort _ hca
      obtain ⟨hpv, hpa⟩ := pow10_val (BoundedNat.convert d) (by rw [hcv]; omega)
      rw [hcv] at hpv
      have hpv' : (essey_v4.Unpriced.pow10 (BoundedNat.convert d)).val = 10 ^ d.val := hpv
      have hp18 : 10 ^ d.val ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) hg
      have hp1 : 1 ≤ 10 ^ d.val := ten_pow_pos _
      have hbig : (2 ^ 64 - 1) * 10 ^ 18 < (2 : Nat) ^ 256 := by decide
      have hmm : m.val * 10 ^ d.val < 2 ^ 256 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt m.property) hp18) hbig
      have hcm : c.val * 10 ^ d.val < 2 ^ 256 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt c.property) hp18) hbig
      have hma : BoundedNat.mul_aborts (BoundedNat.convert m : BoundedNat (2^256))
          (essey_v4.Unpriced.pow10 (BoundedNat.convert d)) = false :=
        (bn_mul_aborts_eq_false_iff _ _).mpr (by rw [c256, hpv']; exact hmm)
      have hmc : BoundedNat.mul_aborts (BoundedNat.convert c : BoundedNat (2^256))
          (essey_v4.Unpriced.pow10 (BoundedNat.convert d)) = false :=
        (bn_mul_aborts_eq_false_iff _ _).mpr (by rw [c256, hpv']; exact hcm)
      have hda : ∀ X : BoundedNat (2^256), BoundedNat.div_aborts X (essey_v4.Unpriced.pow10 (BoundedNat.convert d)) =
          false := fun X => (bn_div_aborts_eq_false_iff _ _).mpr (by rw [hpv']; omega)
      have hq : BoundedNat.convert_aborts (bound_to := 2^64) (BoundedNat.div (BoundedNat.convert m : BoundedNat (2^256))
          (essey_v4.Unpriced.pow10 (BoundedNat.convert d))) = false :=
        (bn_convert_aborts_eq_false_iff _).mpr (by
          rw [divv, c256]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) m.property)
      have haa : BoundedNat.add_aborts (BoundedNat.convert c : BoundedNat (2^256))
          (essey_v4.Unpriced.pow10 (BoundedNat.convert d)) = false :=
        (bn_add_aborts_eq_false_iff _ _).mpr (by
          rw [c256, hpv']; have := c.property; have : (2 : Nat) ^ 64 + 10 ^ 18 < 2 ^ 256 := by decide
          omega)
      have hav := bn_add_val_of_no_abort _ _ haa
      rw [c256, hpv'] at hav
      have hsa : BoundedNat.sub_aborts (BoundedNat.add (BoundedNat.convert c : BoundedNat (2^256))
          (essey_v4.Unpriced.pow10 (BoundedNat.convert d))) (1 : BoundedNat (2^256)) = false :=
        (bn_sub_aborts_eq_false_iff_le _ _).mpr (by rw [hav, h1]; omega)
      have hr : BoundedNat.convert_aborts (bound_to := 2^64) (BoundedNat.div (BoundedNat.sub (BoundedNat.add
          (BoundedNat.convert c : BoundedNat (2^256)) (essey_v4.Unpriced.pow10 (BoundedNat.convert d)))
          (1 : BoundedNat (2^256))) (essey_v4.Unpriced.pow10 (BoundedNat.convert d))) = false :=
        (bn_convert_aborts_eq_false_iff _).mpr (by
          rw [divv, bn_sub_val_eq, hav, h1, hpv', Nat.div_lt_iff_lt_mul (by omega)]
          have := c.property
          omega)
      have hpa' : essey_v4.Unpriced.pow10.aborts (BoundedNat.convert d) = .NoAbort := hpa
      simp only [hgt, hca, hpa', hma, hmc, hda, hq, haa, hsa, hr, Bool.false_eq_true, if_false]
      split
      · cases hx : BoundedNat.gt (BoundedNat.mul (BoundedNat.convert m : BoundedNat (2^256))
            (essey_v4.Unpriced.pow10 (BoundedNat.convert d))) essey_v4.Unpriced.large_uint_u256_18446744073709551615
        · cases hy : BoundedNat.gt (BoundedNat.mul (BoundedNat.convert c : BoundedNat (2^256))
              (essey_v4.Unpriced.pow10 (BoundedNat.convert d))) essey_v4.Unpriced.large_uint_u256_18446744073709551615
          · simp [hx, hy, fits_of_le_cap _ hx, fits_of_le_cap _ hy]
          · simp [hx, hy]
        · simp [hx]
      · rfl
    · have hgt : BoundedNat.gt d (18 : BoundedNat (2^64)) = true := (bn_gt_iff _ _).mpr (by rw [h18]; omega)
      simp only [hgt, if_true]
  unfold essey_v4.Unpriced.align_to_expo.aborts
  by_cases he : BoundedNat.eq f t = true
  · simp only [he, if_true]
  · simp only [he, Bool.false_eq_true, if_false]
    by_cases hg : BoundedNat.gt f t = true
    · have hsa : BoundedNat.sub_aborts f t = false :=
        (bn_sub_aborts_eq_false_iff_le _ _).mpr (Nat.le_of_lt ((bn_gt_iff f t).mp hg))
      simp only [hg, hsa, if_true, Bool.false_eq_true, if_false, hd]
    · have hne : f.val ≠ t.val := fun h => he ((bn_eq_iff f t).mpr h)
      have hle := (bn_gt_eq_false_iff_le f t).mp (Bool.eq_false_iff.mpr hg)
      have hsa : BoundedNat.sub_aborts t f = false := (bn_sub_aborts_eq_false_iff_le _ _).mpr hle
      simp only [hg, hsa, Bool.false_eq_true, if_false, hd]

/-- The forward mirror `unpriced::forward_refused` never aborts. -/
theorem forward_refused_no_abort (spot ema : PythProCompatible.Price.Price) (clock : _root_.Clock.Clock) :
    essey_v4.Unpriced.forward_refused.aborts spot ema clock = .NoAbort := by
  unfold essey_v4.Unpriced.forward_refused.aborts essey_v4.Unpriced.forward_refused.aborts.cont_0
    essey_v4.Unpriced.forward_refused.aborts.cont_0.cont_0 essey_v4.Unpriced.forward_refused.aborts.cont_0.cont_0.cont_0
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_conf.aborts, PythProCompatible.I64.get_is_negative.aborts, u_magnitude_no_abort,
    u_align_no_abort, quote_refused_no_abort]
  repeat' split
  all_goals rfl

/-- `unpriced::pyth_down` aborts only on a wrong feed: it returns exactly when the market is bound to one
of the two Pyth witnesses and to this object. -/
theorem pyth_down_returns_iff (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
    (m : essey_v3_market.Market.Market t0 t1) (obj : _root_.PythProCompatible.Price_info.PriceInfoObject)
    (clock : _root_.Clock.Clock) :
    essey_v4.Unpriced.pyth_down.aborts t0 t1 m obj clock = .NoAbort ↔
      ((m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode)
          essey_v3_oracle_pyth.Pyth_oracle.PythOracleInverse ∨
        m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) essey_v3_oracle_pyth.Pyth_oracle.PythOracle) ∧
      m.feed_id = _root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj) := by
  refine ⟨pyth_down_returns_only_if t0 t1 m obj clock, ?_⟩
  rintro ⟨ho, hf⟩
  unfold essey_v4.Unpriced.pyth_down.aborts essey_v4.Unpriced.pyth_down.aborts.cont_0.cont_0
  simp only [essey_v3_market.Market.oracle_of.aborts, essey_v3_market.Market.oracle_of,
    PythProCompatible.Price_info.get_price_info_from_price_info_object.aborts,
    PythProCompatible.Price_info.get_price_feed.aborts, PythProCompatible.Price_feed.get_price.aborts,
    PythProCompatible.Price_feed.get_ema_price.aborts, hf, beq_self_eq_true,
    (inverse_mirror (_root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj) _ _ clock).1,
    forward_refused_no_abort]
  rcases ho with ho | ho <;> simp [ho]

/-- A5 on an inverse Pyth market, at the door: on a market bound to the `PythOracleInverse` witness and to this
object, `pyth_down` returns, and it is true exactly when the market's reader `pyth_oracle::read_inverse` would
abort on the same object and clock. -/
theorem pyth_down_inverse_iff_reader_aborts (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
    (m : essey_v3_market.Market.Market t0 t1) (obj : _root_.PythProCompatible.Price_info.PriceInfoObject)
    (clock : _root_.Clock.Clock)
    (ho : m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode)
      essey_v3_oracle_pyth.Pyth_oracle.PythOracleInverse)
    (hf : m.feed_id = _root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj) :
    essey_v4.Unpriced.pyth_down.aborts t0 t1 m obj clock = .NoAbort ∧
    (essey_v4.Unpriced.pyth_down t0 t1 m obj clock = true ↔
      essey_v3_oracle_pyth.Pyth_oracle.read_inverse.aborts obj clock ≠ .NoAbort) := by
  refine ⟨(pyth_down_returns_iff t0 t1 m obj clock).mpr ⟨Or.inl ho, hf⟩, ?_⟩
  rw [(read_inverse_unfold obj clock).1]
  unfold essey_v4.Unpriced.pyth_down stored_spot stored_ema
  simp only [essey_v3_market.Market.oracle_of, ho, hf, beq_self_eq_true, if_true, Bool.true_or]
  exact (inverse_mirror _ _ _ clock).2

end Proofs.InverseFacts
