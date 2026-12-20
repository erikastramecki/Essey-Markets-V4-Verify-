/-! The heartbeat floor as a function on natural numbers (`floor.move:30-39`), with its band structure (L2.12),
monotonicity and bound (L2.13). Nothing here depends on the generated model; `Proofs/FloorMath.lean` proves the
model computes `floorSpec`. -/
namespace Proofs.FloorSpec

/-- `FLOOR_RUNGS` (`floor.move:12-15`). -/
def rungs : List Nat :=
  [100, 106, 112, 118, 125, 132, 140, 150, 160, 170, 180, 190, 200, 212, 224, 236, 250, 265, 280, 300,
   315, 335, 355, 375, 400, 425, 450, 475, 500, 530, 560, 600, 630, 670, 710, 750, 800, 850, 900, 950]

/-- The rung search of `floor.move:36-38` with `i` entries left to look at: step down while entry `i - 1` is above
`d`; with none left `d` is its own rung. -/
def snapAt (rs : List Nat) (d : Nat) : Nat → Nat
  | 0 => d
  | i + 1 => if d < rs.getD i 0 then snapAt rs d i else rs.getD i 0

/-- The rung of a three-digit value. -/
def snap (d : Nat) : Nat := snapAt rungs d rungs.length

/-- The scale loop of `floor.move:34` with `f` iterations of fuel: times ten while more than three digits remain. -/
def scaleAt (low : Nat) : Nat → Nat → Nat
  | 0, s => s
  | f + 1, s => if 1000 ≤ low / s then scaleAt low f (s * 10) else s

/-- The scale that leaves the top three digits of `low`. Fuel `low` is always enough (`scaleAt_spec`). -/
def scaleOf (low : Nat) : Nat := scaleAt low low 1

/-- `rung(low)`: the top three digits snapped down to `FLOOR_RUNGS`, at the scale of `low`. -/
def rung (low : Nat) : Nat := snap (low / scaleOf low) * scaleOf low

/-- `floor(rung(low) · (10000 − 500·k) / 10000)`, the stated formula of L2.11. -/
def floorSpec (low k : Nat) : Nat := rung low * (10000 - 500 * k) / 10000

theorem snapAt_le (rs : List Nat) (d : Nat) : ∀ i, snapAt rs d i ≤ d
  | 0 => Nat.le_refl d
  | i + 1 => by
    unfold snapAt
    split
    · exact snapAt_le rs d i
    · omega

/-- The search returns `d` when every entry it saw is above `d`, and otherwise the highest entry at or under `d`. -/
theorem snapAt_cases (rs : List Nat) (d : Nat) : ∀ i,
    (snapAt rs d i = d ∧ ∀ j, j < i → d < rs.getD j 0) ∨
      ∃ j, j < i ∧ snapAt rs d i = rs.getD j 0 ∧ rs.getD j 0 ≤ d ∧ ∀ j', j < j' → j' < i → d < rs.getD j' 0
  | 0 => Or.inl ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | i + 1 => by
    unfold snapAt
    by_cases h : d < rs.getD i 0
    · rw [if_pos h]
      rcases snapAt_cases rs d i with ⟨he, hall⟩ | ⟨j, hj, he, hle, hall⟩
      · refine Or.inl ⟨he, fun j hj => ?_⟩
        by_cases hji : j = i
        · rw [hji]; exact h
        · exact hall j (by omega)
      · refine Or.inr ⟨j, by omega, he, hle, fun j' h1 h2 => ?_⟩
        by_cases hji : j' = i
        · rw [hji]; exact h
        · exact hall j' h1 (by omega)
    · rw [if_neg h]
      exact Or.inr ⟨i, by omega, rfl, by omega, fun j' h1 h2 => by omega⟩

/-- L2.12: `FLOOR_RUNGS` has 40 entries. -/
theorem rungs_length : rungs.length = 40 := rfl

/-- L2.12: `FLOOR_RUNGS` is strictly increasing. -/
theorem rungs_increasing : ∀ i, i < 40 → ∀ j, j < 40 → i < j → rungs.getD i 0 < rungs.getD j 0 := by
  decide

/-- L2.12: every rung is a three-digit number, from 100 to 950. -/
theorem rungs_range : ∀ i, i < 40 → 100 ≤ rungs.getD i 0 ∧ rungs.getD i 0 ≤ 950 := by
  decide

/-- L2.12: a value under 100 is its own rung. -/
theorem snap_small (d : Nat) (h : d < 100) : snap d = d := by
  unfold snap
  rw [rungs_length]
  rcases snapAt_cases rungs d 40 with ⟨he, _⟩ | ⟨j, hj, _, hle, _⟩
  · exact he
  · have := (rungs_range j hj).1
    omega

/-- L2.12: from 100 up, the rung is the one entry of `FLOOR_RUNGS` at or under `d` with every later entry above
`d`. -/
theorem snap_band (d : Nat) (h : 100 ≤ d) :
    ∃ j, j < 40 ∧ snap d = rungs.getD j 0 ∧ rungs.getD j 0 ≤ d ∧ ∀ j', j < j' → j' < 40 → d < rungs.getD j' 0 := by
  unfold snap
  rw [rungs_length]
  rcases snapAt_cases rungs d 40 with ⟨_, hall⟩ | hex
  · have h0 := hall 0 (by omega)
    have : rungs.getD 0 0 = 100 := rfl
    omega
  · exact hex

theorem snap_le (d : Nat) : snap d ≤ d := snapAt_le rungs d rungs.length

/-- The rung is the largest entry at or under `d`. -/
theorem snap_max (d : Nat) (h : 100 ≤ d) (j' : Nat) (hj' : j' < 40) (hle : rungs.getD j' 0 ≤ d) :
    rungs.getD j' 0 ≤ snap d := by
  obtain ⟨j, hj, he, _, hall⟩ := snap_band d h
  rw [he]
  by_cases hlt : j < j'
  · have := hall j' hlt hj'
    omega
  · by_cases heq : j' = j
    · rw [heq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (rungs_increasing j' hj' j hj (by omega))

theorem snap_ge_100 (d : Nat) (h : 100 ≤ d) : 100 ≤ snap d := by
  obtain ⟨j, hj, he, _, _⟩ := snap_band d h
  rw [he]
  exact (rungs_range j hj).1

/-- The scale loop ends on `s · 10^e` with at most three digits left, and exactly three once it has stepped. -/
theorem scaleAt_spec (low : Nat) : ∀ f s, 1 ≤ s → low / s ≤ f →
    ∃ e, scaleAt low f s = s * 10 ^ e ∧ low / (s * 10 ^ e) < 1000 ∧ (e = 0 ∨ 100 ≤ low / (s * 10 ^ e))
  | 0, s, _, hf => ⟨0, by simp [scaleAt], by simp; omega, Or.inl rfl⟩
  | f + 1, s, hs, hf => by
    unfold scaleAt
    by_cases h : 1000 ≤ low / s
    · rw [if_pos h]
      have hd : low / (s * 10) = low / s / 10 := (Nat.div_div_eq_div_mul low s 10).symm
      obtain ⟨e, he, hlt, hor⟩ := scaleAt_spec low f (s * 10) (by omega) (by rw [hd]; omega)
      have hp : s * 10 * 10 ^ e = s * 10 ^ (e + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ e)]
      rw [hp] at he hlt hor
      refine ⟨e + 1, he, hlt, Or.inr ?_⟩
      rcases hor with h0 | h100
      · rw [h0]
        have : s * 10 ^ (0 + 1) = s * 10 := by simp
        rw [this, hd]
        omega
      · exact h100
    · rw [if_neg h]
      exact ⟨0, by simp, by simp; omega, Or.inl rfl⟩

/-- L2.12: the scale of `low` is a power of ten that leaves at most three digits, and exactly three unless the
power is `10^0`. -/
theorem scaleOf_spec (low : Nat) :
    ∃ e, scaleOf low = 10 ^ e ∧ low / 10 ^ e < 1000 ∧ (e = 0 ∨ 100 ≤ low / 10 ^ e) := by
  obtain ⟨e, he, hlt, hor⟩ := scaleAt_spec low low 1 (Nat.le_refl 1) (by simp)
  rw [Nat.one_mul] at he hlt hor
  exact ⟨e, he, hlt, hor⟩

theorem pow10_pos (e : Nat) : 0 < 10 ^ e := Nat.pow_pos (by decide)

theorem pow10_step (a b : Nat) (h : a < b) : 10 * 10 ^ a ≤ 10 ^ b := by
  have h1 : 10 ^ (a + 1) ≤ 10 ^ b := Nat.pow_le_pow_right (by decide) h
  rw [Nat.pow_succ, Nat.mul_comm] at h1
  exact h1

/-- L2.12: that power of ten is unique, so every value has exactly one decade. -/
theorem decade_unique (low a b : Nat) (ha : low / 10 ^ a < 1000 ∧ (a = 0 ∨ 100 ≤ low / 10 ^ a))
    (hb : low / 10 ^ b < 1000 ∧ (b = 0 ∨ 100 ≤ low / 10 ^ b)) : a = b := by
  have key : ∀ x y, x < y → low / 10 ^ x < 1000 → (y = 0 ∨ 100 ≤ low / 10 ^ y) → False := by
    intro x y hxy hx hy
    rcases hy with h0 | h100
    · omega
    · have h1 : 100 * 10 ^ y ≤ low := (Nat.le_div_iff_mul_le (pow10_pos y)).mp h100
      have h2 : low < 1000 * 10 ^ x := (Nat.div_lt_iff_lt_mul (pow10_pos x)).mp hx
      have h3 := pow10_step x y hxy
      omega
  by_cases h1 : a < b
  · exact (key a b h1 ha.1 hb.2).elim
  · by_cases h2 : b < a
    · exact (key b a h2 hb.1 ha.2).elim
    · omega

theorem scaleOf_pos (low : Nat) : 0 < scaleOf low := by
  obtain ⟨e, he, _, _⟩ := scaleOf_spec low
  rw [he]
  exact pow10_pos e

/-- L2.13 (bound): the rung never exceeds the value. -/
theorem rung_le (low : Nat) : rung low ≤ low := by
  unfold rung
  have h1 := snap_le (low / scaleOf low)
  have h2 := Nat.div_mul_le_self low (scaleOf low)
  exact Nat.le_trans (Nat.mul_le_mul_right _ h1) h2

/-- L2.12: under 100 a value is its own rung. -/
theorem rung_small (low : Nat) (h : low < 100) : rung low = low := by
  obtain ⟨e, he, hlt, hor⟩ := scaleOf_spec low
  have he0 : e = 0 := by
    rcases hor with h0 | h100
    · exact h0
    · have := Nat.div_le_self low (10 ^ e)
      omega
  unfold rung
  rw [he, he0]
  simp
  exact snap_small low h

/-- L2.12, existence: from 100 up, `low` lies in the band of exactly the rung `rung low` names: entry `j` of
`FLOOR_RUNGS` at decade `e`, with `rungs[j] · 10^e ≤ low` and `low` under the next band's start. -/
theorem rung_band (low : Nat) (h : 100 ≤ low) :
    ∃ e j, j < 40 ∧ rung low = rungs.getD j 0 * 10 ^ e ∧ rungs.getD j 0 * 10 ^ e ≤ low ∧
      low < 1000 * 10 ^ e ∧ ∀ j', j < j' → j' < 40 → low < rungs.getD j' 0 * 10 ^ e := by
  obtain ⟨e, he, hlt, hor⟩ := scaleOf_spec low
  have hd : 100 ≤ low / 10 ^ e := by
    rcases hor with h0 | h100
    · rw [h0]; simp; exact h
    · exact h100
  obtain ⟨j, hj, hs, hle, hall⟩ := snap_band (low / 10 ^ e) hd
  refine ⟨e, j, hj, ?_, ?_, ?_, ?_⟩
  · unfold rung
    rw [he, hs]
  · exact (Nat.le_div_iff_mul_le (pow10_pos e)).mp hle
  · exact (Nat.div_lt_iff_lt_mul (pow10_pos e)).mp hlt
  · intro j' h1 h2
    exact (Nat.div_lt_iff_lt_mul (pow10_pos e)).mp (hall j' h1 h2)

/-- L2.12, uniqueness: two bands that both hold `low` are the same band. With `rung_band` and `rung_small`, every
value has exactly one rung. -/
theorem band_unique (low e j e' j' : Nat) (hj : j < 40) (hj' : j' < 40)
    (h1 : rungs.getD j 0 * 10 ^ e ≤ low) (h2 : low < 1000 * 10 ^ e)
    (h3 : ∀ i, j < i → i < 40 → low < rungs.getD i 0 * 10 ^ e)
    (h1' : rungs.getD j' 0 * 10 ^ e' ≤ low) (h2' : low < 1000 * 10 ^ e')
    (h3' : ∀ i, j' < i → i < 40 → low < rungs.getD i 0 * 10 ^ e') : e = e' ∧ j = j' := by
  have hr := (rungs_range j hj).1
  have hr' := (rungs_range j' hj').1
  have hee : e = e' := by
    have key : ∀ x y, x < y → low < 1000 * 10 ^ x → 100 * 10 ^ y ≤ low → False := by
      intro x y hxy hx hy
      have := pow10_step x y hxy
      omega
    have ha : 100 * 10 ^ e ≤ low := Nat.le_trans (Nat.mul_le_mul_right _ hr) h1
    have hb : 100 * 10 ^ e' ≤ low := Nat.le_trans (Nat.mul_le_mul_right _ hr') h1'
    by_cases c1 : e < e'
    · exact (key e e' c1 h2 hb).elim
    · by_cases c2 : e' < e
      · exact (key e' e c2 h2' ha).elim
      · omega
  subst hee
  refine ⟨rfl, ?_⟩
  by_cases c1 : j < j'
  · exact absurd (h3 j' c1 hj') (Nat.not_lt.mpr h1')
  · by_cases c2 : j' < j
    · exact absurd (h3' j c2 hj) (Nat.not_lt.mpr h1)
    · omega

/-- A grid point: a value under 100, or a rung at some decade. -/
def Grid (g : Nat) : Prop := g < 100 ∨ ∃ e j, j < 40 ∧ g = rungs.getD j 0 * 10 ^ e

theorem rung_grid (low : Nat) : Grid (rung low) := by
  by_cases h : low < 100
  · rw [rung_small low h]
    exact Or.inl h
  · obtain ⟨e, j, hj, he, _⟩ := rung_band low (by omega)
    exact Or.inr ⟨e, j, hj, he⟩

/-- `rung low` is the largest grid point at or under `low`. -/
theorem rung_max (low g : Nat) (hg : Grid g) (hle : g ≤ low) : g ≤ rung low := by
  by_cases h : low < 100
  · rw [rung_small low h]
    exact hle
  · obtain ⟨e, j, hj, he, h1, h2, h3⟩ := rung_band low (by omega)
    have hr := (rungs_range j hj).1
    have hbase : 100 * 10 ^ e ≤ rung low := by
      rw [he]
      exact Nat.mul_le_mul_right _ hr
    have hp := pow10_pos e
    rcases hg with hs | ⟨e', j', hj', hge⟩
    · omega
    · have hr' := rungs_range j' hj'
      by_cases c1 : e' < e
      · have := pow10_step e' e c1
        have : g ≤ 950 * 10 ^ e' := by
          rw [hge]
          exact Nat.mul_le_mul_right _ hr'.2
        omega
      · by_cases c2 : e < e'
        · have := pow10_step e e' c2
          have : 100 * 10 ^ e' ≤ g := by
            rw [hge]
            exact Nat.mul_le_mul_right _ hr'.1
          omega
        · have hee : e' = e := by omega
          subst hee
          rw [he, hge]
          apply Nat.mul_le_mul_right
          by_cases c3 : j < j'
          · have := h3 j' c3 hj'
            omega
          · by_cases c4 : j' = j
            · rw [c4]; exact Nat.le_refl _
            · exact Nat.le_of_lt (rungs_increasing j' hj' j hj (by omega))

/-- L2.13: the rung is monotone. -/
theorem rung_mono (a b : Nat) (h : a ≤ b) : rung a ≤ rung b :=
  rung_max b (rung a) (rung_grid a) (Nat.le_trans (rung_le a) h)

/-- L2.13: the floor is monotone in the price for every step `k`. -/
theorem floorSpec_mono (a b k : Nat) (h : a ≤ b) : floorSpec a k ≤ floorSpec b k :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (rung_mono a b h))

/-- L2.13: the floor is at most `low · (10000 − 500·k) / 10000`. -/
theorem floorSpec_le (low k : Nat) : floorSpec low k ≤ low * (10000 - 500 * k) / 10000 :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (rung_le low))

/-- The floor never exceeds the price. -/
theorem floorSpec_le_low (low k : Nat) : floorSpec low k ≤ low := by
  have h := floorSpec_le low k
  have h2 : low * (10000 - 500 * k) ≤ low * 10000 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h3 : low * (10000 - 500 * k) / 10000 ≤ low := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 10000]
    exact h2
  exact Nat.le_trans h h3

/-- The floor falls as the step count rises. -/
theorem floorSpec_anti (low k k' : Nat) (h : k ≤ k') : floorSpec low k' ≤ floorSpec low k :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

end Proofs.FloorSpec
