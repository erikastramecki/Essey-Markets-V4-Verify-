-- sui-lean:proof-source v1
import essey_v4_formal_smoke.Floor_smoke

-- sui-lean:obligation-fingerprint v1 name=heartbeat_floor_asserts_correct sha256=2fc1b2a5e5f3da71ce2f6368f550ba177daaf1e90dc286f5a363140513441d65
namespace essey_v4_formal_smoke.Floor_smoke_Proofs

open essey_v4.Floor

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem heartbeat_floor_asserts_correct (low : BoundedNat (2^64)) (k : BoundedNat (2^64)) : essey_v4_formal_smoke.Floor_smoke.heartbeat_floor_asserts_correct low k :=
  by
  unfold essey_v4_formal_smoke.Floor_smoke.heartbeat_floor_asserts_correct
    essey_v4_formal_smoke.Floor_smoke.heartbeat_floor_spec.asserts heartbeat_floor.aborts
  have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have h4 : (4 : BoundedNat (2^64)).val = 4 := rfl
  have h8 : (8 : BoundedNat (2^64)).val = 8 := rfl
  by_cases hk : k.val = 1 ∨ k.val = 4 ∨ k.val = 8
  · have hok := floor_while0_no_abort _ (1 : BoundedNat (2^64)) low k (Nat.le_refl _) (by decide)
      (by omega)
    simp [MoveVector.contains.aborts, bn_eq_iff_val_eq, h1, h4, h8, hok, hk]
  · simp only [not_or] at hk
    obtain ⟨hk1, hk4, hk8⟩ := hk
    simp [MoveVector.contains.aborts, bn_eq_iff_val_eq, h1, h4, h8, hk1, hk4, hk8, BoundedNat.eq]

end essey_v4_formal_smoke.Floor_smoke_Proofs
export essey_v4_formal_smoke.Floor_smoke_Proofs (heartbeat_floor_asserts_correct)
