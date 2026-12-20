import essey_v4.Floor
import Proofs.NatBool
import Proofs.FloorSpec

/-! L2.11, A1 and L2.8 over the generated model of `floor.move`: `heartbeat_floor` computes `FloorSpec.floorSpec` and
aborts exactly off the steps 1, 4, 8; `floors` is the three floors of the lower price; `hb_gap_s` is 120 or 3,000. -/
namespace Proofs.FloorMath

open essey_v4.Floor Proofs.NatBool Proofs.FloorSpec

set_option linter.unusedSimpArgs false

theorem getD_val (rs : List (BoundedNat (2^64))) (i : Nat) :
    (rs.getD i default).val = (rs.map (fun x => x.val)).getD i 0 := by
  induction rs generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ n => simpa using ih n

/-- The closing arithmetic of `floor.move:39` on a rung and a scale. -/
noncomputable def tailBN (k scale rung : BoundedNat (2^64)) : BoundedNat (2^64) :=
  (BoundedNat.convert (BoundedNat.div (BoundedNat.mul
    (BoundedNat.convert (BoundedNat.mul rung scale) : BoundedNat (2^128))
    (BoundedNat.sub large_uint_u128_10000
      (BoundedNat.mul (BoundedNat.convert k : BoundedNat (2^128)) (500 : BoundedNat (2^128)))))
    large_uint_u128_10000) : BoundedNat (2^64))

/-- `(rung · scale) as u128 · (10000 − k · 500) / 10000` without overflow while `rung · scale` fits a u64 and
`k ≤ 8`. -/
theorem tailBN_val (k scale rung : BoundedNat (2^64)) (hk : k.val ≤ 8) (hm : rung.val * scale.val < 2^64) :
    (tailBN k scale rung).val = rung.val * scale.val * (10000 - k.val * 500) / 10000 := by
  have h10000 := large_uint_u128_10000_val
  have hm128 : (BoundedNat.mul rung scale).val = rung.val * scale.val := mul_val _ _ hm
  have hcm : (BoundedNat.convert (BoundedNat.mul rung scale) : BoundedNat (2^128)).val
      = rung.val * scale.val := by
    rw [conv_val _ (by rw [hm128]; omega), hm128]
  have hck : (BoundedNat.convert k : BoundedNat (2^128)).val = k.val := conv_val _ (by omega)
  have h500 : (500 : BoundedNat (2^128)).val = 500 := rfl
  have hkm : (BoundedNat.mul (BoundedNat.convert k : BoundedNat (2^128)) (500 : BoundedNat (2^128))).val
      = k.val * 500 := by
    rw [mul_val _ _ (by rw [hck, h500]; omega), hck, h500]
  have hd : (BoundedNat.sub large_uint_u128_10000
      (BoundedNat.mul (BoundedNat.convert k : BoundedNat (2^128)) (500 : BoundedNat (2^128)))).val
      = 10000 - k.val * 500 := by
    show large_uint_u128_10000.val - _ = _
    rw [h10000, hkm]
  have hle := Nat.mul_le_mul_left (rung.val * scale.val) (Nat.sub_le 10000 (k.val * 500))
  have hx : (BoundedNat.mul (BoundedNat.convert (BoundedNat.mul rung scale) : BoundedNat (2^128))
      (BoundedNat.sub large_uint_u128_10000
        (BoundedNat.mul (BoundedNat.convert k : BoundedNat (2^128)) (500 : BoundedNat (2^128))))).val
      = rung.val * scale.val * (10000 - k.val * 500) := by
    rw [mul_val _ _ (by rw [hcm, hd]; omega), hcm, hd]
  have hq : (BoundedNat.div (BoundedNat.mul (BoundedNat.convert (BoundedNat.mul rung scale) : BoundedNat (2^128))
      (BoundedNat.sub large_uint_u128_10000
        (BoundedNat.mul (BoundedNat.convert k : BoundedNat (2^128)) (500 : BoundedNat (2^128)))))
      large_uint_u128_10000).val = rung.val * scale.val * (10000 - k.val * 500) / 10000 := by
    show _ / large_uint_u128_10000.val = _
    rw [hx, h10000]
  have hlt : rung.val * scale.val * (10000 - k.val * 500) / 10000 ≤ rung.val * scale.val := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 10000]
    exact hle
  unfold tailBN
  rw [conv_val _ (by rw [hq]; omega), hq]

/-- The rung search of the model from index `i`: it ends on the closing arithmetic over `snapAt`. -/
theorem while1_eq (rs : List (BoundedNat (2^64))) : ∀ (n : Nat) (i digits k scale : BoundedNat (2^64)),
    i.val ≤ n → i.val ≤ rs.length →
    ∃ r : BoundedNat (2^64), r.val = snapAt (rs.map (fun x => x.val)) digits.val i.val ∧
      heartbeat_floor.while_1 i digits rs k scale = tailBN k scale r := by
  intro n
  have v0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  induction n with
  | zero =>
    intro i digits k scale hn hlen
    have hi : i.val = 0 := by omega
    refine ⟨digits, ?_, ?_⟩
    · rw [hi]; rfl
    · rw [heartbeat_floor.while_1.eq_1]
      simp [heartbeat_floor.while_1.after, BoundedNat.gt, BoundedNat.eq, hi, tailBN, v0]
  | succ n ih =>
    intro i digits k scale hn hlen
    by_cases hi : i.val = 0
    · refine ⟨digits, ?_, ?_⟩
      · rw [hi]; rfl
      · rw [heartbeat_floor.while_1.eq_1]
        simp [heartbeat_floor.while_1.after, BoundedNat.gt, BoundedNat.eq, hi, tailBN, v0]
    · have hgt : BoundedNat.gt i (0 : BoundedNat (2^64)) = true := by
        show Nat.blt 0 i.val = true
        exact nat_blt_eq_true (by omega)
      have hsv : (BoundedNat.sub i (1 : BoundedNat (2^64))).val = i.val - 1 := rfl
      have heq : BoundedNat.eq i (0 : BoundedNat (2^64)) = false := by
        show Nat.beq i.val 0 = false
        exact nat_beq_eq_false_of_ne hi
      have hsn : snapAt (rs.map (fun x => x.val)) digits.val i.val
          = if digits.val < (rs.map (fun x => x.val)).getD (i.val - 1) 0
            then snapAt (rs.map (fun x => x.val)) digits.val (i.val - 1)
            else (rs.map (fun x => x.val)).getD (i.val - 1) 0 := by
        obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
        rw [hm]
        rfl
      have hb : (_root_.MoveVector.borrow (BoundedNat (2^64)) rs (BoundedNat.sub i (1 : BoundedNat (2^64)))).val
          = (rs.map (fun x => x.val)).getD (i.val - 1) 0 := by
        show (rs.getD (BoundedNat.sub i (1 : BoundedNat (2^64))).val default).val = _
        rw [hsv, getD_val]
      by_cases hg : digits.val < (rs.map (fun x => x.val)).getD (i.val - 1) 0
      · obtain ⟨r, hr, he⟩ := ih (BoundedNat.sub i (1 : BoundedNat (2^64))) digits k scale
          (by rw [hsv]; omega) (by rw [hsv]; omega)
        refine ⟨r, ?_, ?_⟩
        · rw [hsn, if_pos hg, hr, hsv]
        · have hc : BoundedNat.gt (_root_.MoveVector.borrow (BoundedNat (2^64)) rs
              (BoundedNat.sub i (1 : BoundedNat (2^64)))) digits = true := by
            show Nat.blt digits.val _ = true
            rw [hb]
            exact nat_blt_eq_true hg
          rw [heartbeat_floor.while_1.eq_1]
          simp only [hgt, hc, if_true]
          exact he
      · refine ⟨_root_.MoveVector.borrow (BoundedNat (2^64)) rs (BoundedNat.sub i (1 : BoundedNat (2^64))), ?_, ?_⟩
        · rw [hsn, if_neg hg, hb]
        · have hc : BoundedNat.gt (_root_.MoveVector.borrow (BoundedNat (2^64)) rs
              (BoundedNat.sub i (1 : BoundedNat (2^64)))) digits = false := by
            show Nat.blt digits.val _ = false
            rw [hb]
            exact nat_blt_eq_false hg
          rw [heartbeat_floor.while_1.eq_1]
          simp only [hgt, hc, if_true, Bool.false_eq_true, if_false]
          simp only [heartbeat_floor.while_1.after, heq, Bool.false_eq_true, if_false]
          rfl

/-- The scale loop of the model: it ends on `scaleAt` and never overflows. -/
theorem while0_eq : ∀ (n : Nat) (scale low k : BoundedNat (2^64)), low.val / scale.val ≤ n → 1 ≤ scale.val →
    ∃ sc : BoundedNat (2^64), sc.val = scaleAt low.val n scale.val ∧
      heartbeat_floor.while_0 scale low k = heartbeat_floor.while_0.after sc low k := by
  intro n
  induction n with
  | zero =>
    intro scale low k hn hs
    have hge : BoundedNat.ge (BoundedNat.div low scale) (1000 : BoundedNat (2^64)) = false := by
      show (!Nat.blt (low.val / scale.val) 1000) = false
      rw [nat_blt_eq_true (by omega)]
      rfl
    refine ⟨scale, rfl, ?_⟩
    rw [heartbeat_floor.while_0.eq_1]
    simp only [hge, Bool.false_eq_true, if_false]
  | succ n ih =>
    intro scale low k hn hs
    have hlow := low.property
    by_cases hq : 1000 ≤ low.val / scale.val
    · have hge : BoundedNat.ge (BoundedNat.div low scale) (1000 : BoundedNat (2^64)) = true := by
        show (!Nat.blt (low.val / scale.val) 1000) = true
        rw [nat_blt_eq_false (by omega)]
        rfl
      have hs1000 : scale.val * 1000 ≤ low.val := by
        have h1 := Nat.div_mul_le_self low.val scale.val
        have h2 := Nat.mul_le_mul_left scale.val hq
        have hc : low.val / scale.val * scale.val = scale.val * (low.val / scale.val) := Nat.mul_comm _ _
        omega
      have hmv : (BoundedNat.mul scale (10 : BoundedNat (2^64))).val = scale.val * 10 :=
        mul_val _ _ (by show scale.val * 10 < 2^64; omega)
      obtain ⟨sc, hsc, he⟩ := ih (BoundedNat.mul scale (10 : BoundedNat (2^64))) low k
        (by rw [hmv, ← Nat.div_div_eq_div_mul]; omega) (by rw [hmv]; omega)
      refine ⟨sc, ?_, ?_⟩
      · rw [hsc, hmv]
        show _ = if 1000 ≤ low.val / scale.val then scaleAt low.val n (scale.val * 10) else scale.val
        rw [if_pos hq]
      · rw [heartbeat_floor.while_0.eq_1]
        simp only [hge, if_true]
        exact he
    · have hge : BoundedNat.ge (BoundedNat.div low scale) (1000 : BoundedNat (2^64)) = false := by
        show (!Nat.blt (low.val / scale.val) 1000) = false
        rw [nat_blt_eq_true (by omega)]
        rfl
      refine ⟨scale, ?_, ?_⟩
      · show _ = if 1000 ≤ low.val / scale.val then scaleAt low.val n (scale.val * 10) else scale.val
        rw [if_neg hq]
      · rw [heartbeat_floor.while_0.eq_1]
        simp only [hge, Bool.false_eq_true, if_false]

/-- `FLOOR_RUNGS` as the model holds it. -/
def rungsBN : List (BoundedNat (2^64)) :=
  [(100 : BoundedNat (2^64)), (106 : BoundedNat (2^64)), (112 : BoundedNat (2^64)), (118 : BoundedNat (2^64)),
   (125 : BoundedNat (2^64)), (132 : BoundedNat (2^64)), (140 : BoundedNat (2^64)), (150 : BoundedNat (2^64)),
   (160 : BoundedNat (2^64)), (170 : BoundedNat (2^64)), (180 : BoundedNat (2^64)), (190 : BoundedNat (2^64)),
   (200 : BoundedNat (2^64)), (212 : BoundedNat (2^64)), (224 : BoundedNat (2^64)), (236 : BoundedNat (2^64)),
   (250 : BoundedNat (2^64)), (265 : BoundedNat (2^64)), (280 : BoundedNat (2^64)), (300 : BoundedNat (2^64)),
   (315 : BoundedNat (2^64)), (335 : BoundedNat (2^64)), (355 : BoundedNat (2^64)), (375 : BoundedNat (2^64)),
   (400 : BoundedNat (2^64)), (425 : BoundedNat (2^64)), (450 : BoundedNat (2^64)), (475 : BoundedNat (2^64)),
   (500 : BoundedNat (2^64)), (530 : BoundedNat (2^64)), (560 : BoundedNat (2^64)), (600 : BoundedNat (2^64)),
   (630 : BoundedNat (2^64)), (670 : BoundedNat (2^64)), (710 : BoundedNat (2^64)), (750 : BoundedNat (2^64)),
   (800 : BoundedNat (2^64)), (850 : BoundedNat (2^64)), (900 : BoundedNat (2^64)), (950 : BoundedNat (2^64))]

theorem rungsBN_vals : rungsBN.map (fun x => x.val) = rungs := by decide

theorem steps_contain (k : BoundedNat (2^64)) (hk : k.val = 1 ∨ k.val = 4 ∨ k.val = 8) :
    _root_.MoveVector.contains (BoundedNat (2^64))
      [(1 : BoundedNat (2^64)), (4 : BoundedNat (2^64)), (8 : BoundedNat (2^64))] k = true := by
  rcases hk with h | h | h
  · have hk1 : k = (1 : BoundedNat (2^64)) := BoundedNat.ext h
    subst hk1
    decide
  · have hk4 : k = (4 : BoundedNat (2^64)) := BoundedNat.ext h
    subst hk4
    decide
  · have hk8 : k = (8 : BoundedNat (2^64)) := BoundedNat.ext h
    subst hk8
    decide

/-- L2.11: for a step of 1, 4 or 8, `heartbeat_floor(low, k)` is `floor(rung(low) · (10000 − 500·k) / 10000)` for
every u64 `low`. -/
theorem heartbeat_floor_value (low k : BoundedNat (2^64)) (hk : k.val = 1 ∨ k.val = 4 ∨ k.val = 8) :
    (heartbeat_floor low k).val = floorSpec low.val k.val := by
  have hlow := low.property
  unfold heartbeat_floor
  simp only [steps_contain k hk, if_true]
  obtain ⟨sc, hsc, he⟩ := while0_eq low.val (1 : BoundedNat (2^64)) low k
    (by show low.val / 1 ≤ low.val; simp) (by decide)
  have hsc' : sc.val = scaleOf low.val := hsc
  have hafter : heartbeat_floor.while_0.after sc low k = heartbeat_floor.while_1
      (_root_.MoveVector.length (BoundedNat (2^64)) rungsBN) (BoundedNat.div low sc) rungsBN k sc := rfl
  have hlen : (_root_.MoveVector.length (BoundedNat (2^64)) rungsBN).val = 40 := rfl
  obtain ⟨r, hr, he1⟩ := while1_eq rungsBN 40 (_root_.MoveVector.length (BoundedNat (2^64)) rungsBN)
    (BoundedNat.div low sc) k sc (by rw [hlen]; exact Nat.le_refl _) (by rw [hlen]; decide)
  have hdv : (BoundedNat.div low sc).val = low.val / sc.val := rfl
  rw [rungsBN_vals, hlen, hdv] at hr
  have hrle : r.val ≤ low.val / sc.val := by
    rw [hr]
    exact snapAt_le rungs _ 40
  have hfit : r.val * sc.val < 2^64 := by
    have h1 := Nat.mul_le_mul_right sc.val hrle
    have h2 := Nat.div_mul_le_self low.val sc.val
    omega
  rw [he, hafter, he1, tailBN_val k sc r (by omega) hfit, hr, hsc']
  unfold floorSpec rung snap
  rw [rungs_length, Nat.mul_comm k.val 500]

theorem bn_convert_val {b1 b2 : Nat} [NeZero b2] (a : BoundedNat b1) (h : a.val < b2) :
    (BoundedNat.convert a : BoundedNat b2).val = a.val := by
  unfold BoundedNat.convert
  simp [h]

theorem bn_mul_val {b : Nat} (x y : BoundedNat b) (h : x.val * y.val < b) :
    (BoundedNat.mul x y).val = x.val * y.val := by
  unfold BoundedNat.mul
  have hb : b > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  simp [hb]
  exact Nat.mod_eq_of_lt h

theorem nat_blt_false {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hh : Nat.blt a b
  · rfl
  · rw [Nat.blt_eq] at hh; omega

theorem floor_cont0_no_abort (k scale rung : BoundedNat (2^64)) (hk : k.val ≤ 8)
    (hm : rung.val * scale.val < 2^64) :
    heartbeat_floor.aborts.while_1.after.cont_0 k scale rung = .NoAbort := by
  have h10000 := large_uint_u128_10000_val
  have hm128 : (BoundedNat.mul rung scale).val = rung.val * scale.val := bn_mul_val _ _ hm
  have hcm : (BoundedNat.convert (BoundedNat.mul rung scale) : BoundedNat (2^128)).val
      = rung.val * scale.val := by
    rw [bn_convert_val _ (by rw [hm128]; omega), hm128]
  have hck : (BoundedNat.convert k : BoundedNat (2^128)).val = k.val :=
    bn_convert_val _ (by omega)
  have h500 : (500 : BoundedNat (2^128)).val = 500 := rfl
  have hkm : (BoundedNat.mul (BoundedNat.convert k : BoundedNat (2^128)) 500).val = k.val * 500 := by
    rw [bn_mul_val _ _ (by rw [hck, h500]; omega), hck, h500]
  have hd : (BoundedNat.sub large_uint_u128_10000
      (BoundedNat.mul (BoundedNat.convert k : BoundedNat (2^128)) 500)).val = 10000 - k.val * 500 := by
    show large_uint_u128_10000.val - _ = _
    rw [h10000, hkm]
  have hx : (BoundedNat.mul (BoundedNat.convert (BoundedNat.mul rung scale) : BoundedNat (2^128))
      (BoundedNat.sub large_uint_u128_10000
        (BoundedNat.mul (BoundedNat.convert k : BoundedNat (2^128)) 500))).val
      = rung.val * scale.val * (10000 - k.val * 500) := by
    rw [bn_mul_val _ _ (by rw [hcm, hd]; have := Nat.mul_le_mul_left (rung.val * scale.val) (Nat.sub_le 10000 (k.val * 500)); omega), hcm, hd]
  unfold heartbeat_floor.aborts.while_1.after.cont_0
  simp only [BoundedNat.mul_aborts, BoundedNat.mul_overflows_eq_false_of_lt _ _ hm,
    BoundedNat.mul_overflows_eq_false_of_lt _ _ (show (BoundedNat.convert k : BoundedNat (2^128)).val *
      (500 : BoundedNat (2^128)).val < 2^128 by rw [hck, h500]; omega),
    BoundedNat.mul_overflows_eq_false_of_lt _ _ (show (BoundedNat.convert (BoundedNat.mul rung scale) : BoundedNat (2^128)).val *
      (BoundedNat.sub large_uint_u128_10000
        (BoundedNat.mul (BoundedNat.convert k : BoundedNat (2^128)) 500)).val < 2^128 by
          rw [hcm, hd]; have := Nat.mul_le_mul_left (rung.val * scale.val) (Nat.sub_le 10000 (k.val * 500)); omega),
    Bool.false_eq_true, if_false]
  have hs : BoundedNat.sub_aborts large_uint_u128_10000
      (BoundedNat.mul (BoundedNat.convert k : BoundedNat (2^128)) 500) = false := by
    simp only [BoundedNat.sub_aborts, BoundedNat.sub_underflows, h10000, hkm]
    exact nat_blt_false (by omega)
  have hdiv : ∀ x : BoundedNat (2^128), BoundedNat.div_aborts x large_uint_u128_10000 = false := by
    intro x
    simp only [BoundedNat.div_aborts, h10000]
    rfl
  have hq : ∀ x : BoundedNat (2^128), x.val = rung.val * scale.val * (10000 - k.val * 500) →
      BoundedNat.convert_aborts (bound_to := 2^64) (BoundedNat.div x large_uint_u128_10000) = false := by
    intro x hxv
    simp only [BoundedNat.convert_aborts]
    have hle : x.val / large_uint_u128_10000.val ≤ rung.val * scale.val := by
      rw [hxv, h10000]
      apply Nat.div_le_of_le_mul
      have := Nat.mul_le_mul_left (rung.val * scale.val) (Nat.sub_le 10000 (k.val * 500))
      rw [Nat.mul_comm 10000]
      exact this
    have : (BoundedNat.div x large_uint_u128_10000).val < 2^64 := by
      show x.val / large_uint_u128_10000.val < 2^64
      omega
    rw [nat_blt_eq_true this]
    rfl
  simp only [hs, hdiv, hq _ hx, Bool.false_eq_true, if_false]

theorem floor_while1_no_abort (rs : List (BoundedNat (2^64))) : ∀ (n : Nat)
    (i digits k scale : BoundedNat (2^64)), i.val ≤ n → i.val ≤ rs.length → k.val ≤ 8 →
    digits.val * scale.val < 2^64 →
    heartbeat_floor.aborts.while_1 i digits rs k scale = .NoAbort := by
  intro n
  induction n with
  | zero =>
    intro i digits k scale hn hlen hk hm
    have hi : i.val = 0 := by omega
    rw [heartbeat_floor.aborts.while_1.eq_1]
    simp [heartbeat_floor.aborts.while_1_step, heartbeat_floor.aborts.while_1.cont_0,
      heartbeat_floor.aborts.while_1.after, BoundedNat.gt, BoundedNat.eq, hi]
    exact floor_cont0_no_abort k scale digits hk hm
  | succ n ih =>
    intro i digits k scale hn hlen hk hm
    rw [heartbeat_floor.aborts.while_1.eq_1]
    by_cases hi : i.val = 0
    · simp [heartbeat_floor.aborts.while_1_step, heartbeat_floor.aborts.while_1.cont_0,
        heartbeat_floor.aborts.while_1.after, BoundedNat.gt, BoundedNat.eq, hi]
      exact floor_cont0_no_abort k scale digits hk hm
    · have hgt : BoundedNat.gt i (0 : BoundedNat (2^64)) = true := by
        show Nat.blt 0 i.val = true
        exact nat_blt_eq_true (by omega)
      have hsub : BoundedNat.sub_aborts i (1 : BoundedNat (2^64)) = false := by
        show Nat.blt i.val 1 = false
        exact nat_blt_false (by omega)
      have hsv : (BoundedNat.sub i (1 : BoundedNat (2^64))).val = i.val - 1 := rfl
      have hbor : MoveVector.borrow.aborts (BoundedNat (2^64)) rs (BoundedNat.sub i 1) = false := by
        simp only [MoveVector.borrow.aborts, hsv]
        simp
        omega
      have heq : BoundedNat.eq i (0 : BoundedNat (2^64)) = false := by
        show Nat.beq i.val 0 = false
        cases h : Nat.beq i.val 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hi
      by_cases hg : digits.val < (rs[(BoundedNat.sub i (1 : BoundedNat (2^64))).val]?.getD default).val
      · simp [heartbeat_floor.aborts.while_1_step, heartbeat_floor.aborts.while_1.cont_0,
          hgt, hsub, hbor, hg]
        exact ih _ _ _ _ (by rw [hsv]; omega) (by rw [hsv]; omega) hk hm
      · have hle : (rs[(BoundedNat.sub i (1 : BoundedNat (2^64))).val]?.getD default).val ≤ digits.val := by
          omega
        have hm' : (rs[(BoundedNat.sub i (1 : BoundedNat (2^64))).val]?.getD default).val * scale.val
            < 2^64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hm
        simp [heartbeat_floor.aborts.while_1_step, heartbeat_floor.aborts.while_1.cont_0,
          heartbeat_floor.aborts.while_1.after, hgt, hsub, hbor, hg, heq]
        exact floor_cont0_no_abort k scale _ hk hm'

theorem floor_while0_no_abort : ∀ (n : Nat) (scale low k : BoundedNat (2^64)),
    low.val / scale.val ≤ n → 1 ≤ scale.val → k.val ≤ 8 →
    heartbeat_floor.aborts.while_0 scale low k = .NoAbort := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro scale low k hn hs hk
    have hlow := low.property
    have hdiv : BoundedNat.div_aborts low scale = false := by
      show Nat.beq scale.val 0 = false
      cases h : Nat.beq scale.val 0
      · rfl
      · have := Nat.eq_of_beq_eq_true h; omega
    have hdv : (BoundedNat.div low scale).val = low.val / scale.val := rfl
    rw [heartbeat_floor.aborts.while_0.eq_1]
    by_cases hq : 1000 ≤ low.val / scale.val
    · have hge : BoundedNat.ge (BoundedNat.div low scale) (1000 : BoundedNat (2^64)) = true := by
        show (!Nat.blt (low.val / scale.val) 1000) = true
        rw [nat_blt_false hq]; rfl
      have hs1000 : scale.val * 1000 ≤ low.val := by
        have := Nat.div_mul_le_self low.val scale.val
        have := Nat.mul_le_mul_left scale.val hq
        have hc : low.val / scale.val * scale.val = scale.val * (low.val / scale.val) :=
          Nat.mul_comm _ _
        omega
      have hm10 : scale.val * (10 : BoundedNat (2^64)).val < 2^64 := by
        show scale.val * 10 < 2^64
        omega
      have hmul : BoundedNat.mul_aborts scale (10 : BoundedNat (2^64)) = false :=
        BoundedNat.mul_overflows_eq_false_of_lt _ _ hm10
      have hmv : (BoundedNat.mul scale (10 : BoundedNat (2^64))).val = scale.val * 10 :=
        bn_mul_val _ _ hm10
      simp only [heartbeat_floor.aborts.while_0_step, hdiv, hge, hmul, Bool.false_eq_true,
        if_false, if_true]
      apply ih (low.val / scale.val / 10) (by omega)
      · rw [hmv, ← Nat.div_div_eq_div_mul]
        exact Nat.le_refl _
      · rw [hmv]; omega
      · exact hk
    · have hge : BoundedNat.ge (BoundedNat.div low scale) (1000 : BoundedNat (2^64)) = false := by
        show (!Nat.blt (low.val / scale.val) 1000) = false
        rw [nat_blt_eq_true (by omega)]; rfl
      simp only [heartbeat_floor.aborts.while_0_step, hdiv, hge, Bool.false_eq_true, if_false]
      simp only [heartbeat_floor.aborts.while_0.after, hdiv, Bool.false_eq_true, if_false]
      apply floor_while1_no_abort _ 40 _ _ _ _ (Nat.le_of_eq rfl) (Nat.le_of_eq rfl) hk
      rw [hdv]
      have := Nat.div_mul_le_self low.val scale.val
      omega

/-- L2.10: on a step of 1, 4 or 8 `heartbeat_floor` does not abort for any u64 `low`: no division by zero, no
overflow, no index out of range. -/
theorem heartbeat_floor_no_abort (low k : BoundedNat (2^64)) (hk : k.val = 1 ∨ k.val = 4 ∨ k.val = 8) :
    heartbeat_floor.aborts low k = .NoAbort := by
  unfold heartbeat_floor.aborts
  have hok := floor_while0_no_abort _ (1 : BoundedNat (2^64)) low k (Nat.le_refl _) (by decide) (by omega)
  simp [_root_.MoveVector.contains.aborts, steps_contain k hk, hok]
  intro n1 n4
  rcases hk with h | h | h
  · exact absurd (BoundedNat.ext h) n1
  · exact absurd (BoundedNat.ext h) n4
  · exact BoundedNat.ext h

/-- L2.10: off the steps 1, 4, 8 it aborts with 47020 (`E_STEP`). -/
theorem heartbeat_floor_abort (low k : BoundedNat (2^64)) (hk : ¬ (k.val = 1 ∨ k.val = 4 ∨ k.val = 8)) :
    ∃ c, heartbeat_floor.aborts low k = .Aborted c ∧ c.code.val = 47020 := by
  have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have h4 : (4 : BoundedNat (2^64)).val = 4 := rfl
  have h8 : (8 : BoundedNat (2^64)).val = 8 := rfl
  simp only [not_or] at hk
  obtain ⟨hk1, hk4, hk8⟩ := hk
  refine ⟨{ code := large_uint_u64_47020 }, ?_, large_uint_u64_47020_val⟩
  unfold heartbeat_floor.aborts
  simp [_root_.MoveVector.contains.aborts, bn_eq_iff_val_eq, h1, h4, h8, hk1, hk4, hk8, BoundedNat.eq]

theorem floors_step (xs acc : List (BoundedNat (2^64))) (x i n low : BoundedNat (2^64)) (hi : i.val < n.val) :
    floors.while_0 (xs ++ [x]) i acc low n =
      floors.while_0 xs (BoundedNat.add i (1 : BoundedNat (2^64))) (acc ++ [heartbeat_floor low x]) low n := by
  have hlt : BoundedNat.lt i n = true := nat_blt_eq_true hi
  rw [floors.while_0.eq_1]
  simp [hlt, _root_.MoveVector.pop_back, _root_.MoveVector.push_back]

theorem floors_done (xs acc : List (BoundedNat (2^64))) (i n low : BoundedNat (2^64)) (hi : ¬ i.val < n.val) :
    floors.while_0 xs i acc low n = acc := by
  have hlt : BoundedNat.lt i n = false := nat_blt_eq_false hi
  rw [floors.while_0.eq_1]
  simp [hlt, floors.while_0.after]

/-- A1: `floors(r)` is `[f(low, 1), f(low, 4), f(low, 8)]` with `low = min(spot, ema)` and `f = heartbeat_floor`. -/
theorem floors_eq (r : _root_.essey_v3_market.Price.Reading) :
    floors r =
      [heartbeat_floor (_root_.U64.min (_root_.essey_v3_market.Price.spot r) (_root_.essey_v3_market.Price.ema r))
          (1 : BoundedNat (2^64)),
        heartbeat_floor (_root_.U64.min (_root_.essey_v3_market.Price.spot r) (_root_.essey_v3_market.Price.ema r))
          (4 : BoundedNat (2^64)),
        heartbeat_floor (_root_.U64.min (_root_.essey_v3_market.Price.spot r) (_root_.essey_v3_market.Price.ema r))
          (8 : BoundedNat (2^64))] := by
  unfold floors
  show floors.while_0 ([(8 : BoundedNat (2^64)), (4 : BoundedNat (2^64))] ++ [(1 : BoundedNat (2^64))])
    (0 : BoundedNat (2^64)) [] _ (3 : BoundedNat (2^64)) = _
  rw [floors_step _ _ _ _ _ _ (by decide)]
  show floors.while_0 ([(8 : BoundedNat (2^64))] ++ [(4 : BoundedNat (2^64))]) _ _ _ _ = _
  rw [floors_step _ _ _ _ _ _ (by decide)]
  show floors.while_0 ([] ++ [(8 : BoundedNat (2^64))]) _ _ _ _ = _
  rw [floors_step _ _ _ _ _ _ (by decide)]
  rw [floors_done _ _ _ _ _ (by decide)]
  rfl

theorem floors_aborts_step (xs acc : List (BoundedNat (2^64))) (x i n low : BoundedNat (2^64)) (hi : i.val < n.val)
    (hx : x.val = 1 ∨ x.val = 4 ∨ x.val = 8) :
    floors.aborts.while_0 (xs ++ [x]) i acc low n =
      floors.aborts.while_0 xs (BoundedNat.add i (1 : BoundedNat (2^64))) (acc ++ [heartbeat_floor low x]) low n := by
  have hlt : BoundedNat.lt i n = true := nat_blt_eq_true hi
  have hnb := n.property
  have hadd : BoundedNat.add_aborts i (1 : BoundedNat (2^64)) = false := by
    show (!Nat.blt (i.val + 1) (2^64)) = false
    rw [nat_blt_eq_true (by omega)]
    rfl
  rw [floors.aborts.while_0.eq_1]
  simp [floors.aborts.while_0_step, hlt, hadd, _root_.MoveVector.pop_back, _root_.MoveVector.push_back,
    _root_.MoveVector.pop_back.aborts, heartbeat_floor_no_abort low x hx]

theorem floors_aborts_done (acc : List (BoundedNat (2^64))) (i n low : BoundedNat (2^64)) (hi : ¬ i.val < n.val) :
    floors.aborts.while_0 [] i acc low n = .NoAbort := by
  have hlt : BoundedNat.lt i n = false := nat_blt_eq_false hi
  rw [floors.aborts.while_0.eq_1]
  simp [floors.aborts.while_0_step, floors.aborts.while_0.after, hlt, _root_.MoveVector.destroy_empty.aborts]

/-- A1: `floors` never aborts. -/
theorem floors_no_abort (r : _root_.essey_v3_market.Price.Reading) : floors.aborts r = .NoAbort := by
  unfold floors.aborts
  simp only [_root_.essey_v3_market.Price.spot.aborts, _root_.essey_v3_market.Price.ema.aborts,
    _root_.U64.min.aborts]
  show floors.aborts.while_0 ([(8 : BoundedNat (2^64)), (4 : BoundedNat (2^64))] ++ [(1 : BoundedNat (2^64))])
    (0 : BoundedNat (2^64)) [] _ (3 : BoundedNat (2^64)) = _
  rw [floors_aborts_step _ _ _ _ _ _ (by decide) (by decide)]
  show floors.aborts.while_0 ([(8 : BoundedNat (2^64))] ++ [(4 : BoundedNat (2^64))]) _ _ _ _ = _
  rw [floors_aborts_step _ _ _ _ _ _ (by decide) (by decide)]
  show floors.aborts.while_0 ([] ++ [(8 : BoundedNat (2^64))]) _ _ _ _ = _
  rw [floors_aborts_step _ _ _ _ _ _ (by decide) (by decide)]
  exact floors_aborts_done _ _ _ _ (by decide)

/-- L2.8: `gap_in_range` returns its argument exactly when it is under 2^32 and aborts 47021 (`E_GAP`) from 2^32
up. -/
theorem gap_in_range_eq (gap : BoundedNat (2^64)) :
    gap_in_range.aborts gap =
      if gap.val < 4294967296 then .NoAbort else .Aborted { code := large_uint_u64_47021 } := by
  have hb := large_uint_u64_4294967296_val
  unfold gap_in_range.aborts
  by_cases h : gap.val < 4294967296
  · simp [hb, h]
  · simp [hb, h, blt_false_iff, Nat.le_of_not_lt h]

theorem gap_in_range_value (gap : BoundedNat (2^64)) (h : gap.val < 4294967296) : gap_in_range gap = gap := by
  have hb := large_uint_u64_4294967296_val
  unfold gap_in_range
  simp [hb, h]

section

variable (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
variable (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]

/-- L2.8: `hb_gap_s` is 120 on a market whose oracle type is `StandinOracle` and 3,000 on every other market. -/
theorem hb_gap_s_value (m : _root_.essey_v3_market.Market.Market t0 t1) :
    hb_gap_s t0 t1 m =
      if (_root_.essey_v3_market.Market.oracle_of t0 t1 m).1 ==
          _root_.Type_name.with_original_ids (U := _root_.TyCode)
            _root_.essey_v3_oracle_local.Standin_oracle.StandinOracle
        then (120 : BoundedNat (2^64)) else (3000 : BoundedNat (2^64)) := by
  unfold hb_gap_s
  rcases hO : _root_.essey_v3_market.Market.oracle_of t0 t1 m with ⟨o, f⟩
  dsimp only
  split
  · exact gap_in_range_value _ (by decide)
  · exact gap_in_range_value _ (by decide)

/-- L2.8: `hb_gap_s` never aborts: both gaps are under the 2^32 bound of `gap_in_range`. -/
theorem hb_gap_s_no_abort (m : _root_.essey_v3_market.Market.Market t0 t1) :
    hb_gap_s.aborts t0 t1 m = .NoAbort := by
  unfold hb_gap_s.aborts
  simp only [_root_.essey_v3_market.Market.oracle_of.aborts]
  rcases hO : _root_.essey_v3_market.Market.oracle_of t0 t1 m with ⟨o, f⟩
  dsimp only
  rw [gap_in_range_eq]
  split <;> rfl

end

end Proofs.FloorMath
