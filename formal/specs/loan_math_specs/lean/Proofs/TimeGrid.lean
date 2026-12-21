import essey_v4.Action

/-! L2.26 and A2 over the generated model of `action.move`: `assert_now` (private, `action.move:674-678`) and
`grid_start_s` (`action.move:669-671`). -/
namespace Proofs.TimeGrid

open essey_v4.Action

set_option linter.unusedSimpArgs false

/-- The clock's whole second. -/
def clockS (clock : _root_.Clock.Clock) : Nat := clock.timestamp_ms.val / 1000

theorem clockS_lt (clock : _root_.Clock.Clock) : clockS clock < 2^64 / 1000 + 1 := by
  have h := clock.timestamp_ms.property
  unfold clockS
  omega

/-- `assert_now` as one expression: the grid test first, then the window. -/
theorem assert_now_eq (now_s : BoundedNat (2^64)) (clock : _root_.Clock.Clock) :
    assert_now.aborts now_s clock =
      if now_s.val % 15 = 0 then
        if now_s.val ≤ clockS clock ∧ clockS clock - now_s.val ≤ 120 then .NoAbort
        else .Aborted { code := large_uint_u64_47054 }
      else .Aborted { code := large_uint_u64_47053 } := by
  have v15 : (15 : BoundedNat (2^64)).val = 15 := rfl
  have v0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have v1000 : (1000 : BoundedNat (2^64)).val = 1000 := rfl
  have v120 : (120 : BoundedNat (2^64)).val = 120 := rfl
  unfold clockS
  by_cases h1 : now_s.val % 15 = 0
  · by_cases h2 : now_s.val ≤ clock.timestamp_ms.val / 1000
    · have h2' : ¬ clock.timestamp_ms.val / 1000 < now_s.val := Nat.not_lt.mpr h2
      by_cases h3 : clock.timestamp_ms.val / 1000 - now_s.val ≤ 120
      · simp [assert_now.aborts, assert_now.aborts.cont_0.cont_0, _root_.Clock.timestamp_ms, BoundedNat.mod,
          BoundedNat.div, BoundedNat.sub, v15, v0, v1000, v120, h1, h2, h2', h3]
      · simp [assert_now.aborts, assert_now.aborts.cont_0.cont_0, _root_.Clock.timestamp_ms, BoundedNat.mod,
          BoundedNat.div, BoundedNat.sub, v15, v0, v1000, v120, h1, h2, h2', h3]
    · simp [assert_now.aborts, assert_now.aborts.cont_0.cont_0, _root_.Clock.timestamp_ms, BoundedNat.mod,
        BoundedNat.div, BoundedNat.sub, v15, v0, v1000, v120, h1, h2]
  · simp [assert_now.aborts, assert_now.aborts.cont_0.cont_0, _root_.Clock.timestamp_ms, BoundedNat.mod,
      BoundedNat.div, BoundedNat.sub, v15, v0, v1000, v120, h1]

/-- L2.26: `assert_now` returns exactly when `now_s` is a multiple of 15, not ahead of the clock's second and at most
120 s behind it. -/
theorem assert_now_returns_iff (now_s : BoundedNat (2^64)) (clock : _root_.Clock.Clock) :
    assert_now.aborts now_s clock = .NoAbort ↔
      now_s.val % 15 = 0 ∧ now_s.val ≤ clockS clock ∧ clockS clock - now_s.val ≤ 120 := by
  rw [assert_now_eq]
  by_cases h1 : now_s.val % 15 = 0
  · by_cases h2 : now_s.val ≤ clockS clock ∧ clockS clock - now_s.val ≤ 120
    · simp [h1, h2]
    · constructor
      · intro h
        rw [if_pos h1, if_neg h2] at h
        cases h
      · intro h
        exact absurd h.2 h2
  · simp [h1]

/-- The abort code of a refused `now_s`: 47053 (`E_NOW_STEP`) off the 15 s grid, 47054 (`E_NOW`) outside the
window. -/
theorem assert_now_abort_code (now_s : BoundedNat (2^64)) (clock : _root_.Clock.Clock) (c : _root_.Abort.AbortCode)
    (h : assert_now.aborts now_s clock = .Aborted c) :
    (now_s.val % 15 ≠ 0 ∧ c.code.val = 47053) ∨ (now_s.val % 15 = 0 ∧ c.code.val = 47054) := by
  rw [assert_now_eq] at h
  by_cases h1 : now_s.val % 15 = 0
  · by_cases h2 : now_s.val ≤ clockS clock ∧ clockS clock - now_s.val ≤ 120
    · simp only [h1, h2, if_true] at h
      cases h
    · simp only [h1, h2, if_true, if_false] at h
      cases h
      exact Or.inr ⟨h1, large_uint_u64_47054_val⟩
  · simp only [h1, if_false] at h
    cases h
    exact Or.inl ⟨h1, large_uint_u64_47053_val⟩

/-- `u64::div_ceil(x, 300)` is `⌈x / 300⌉` and does not abort while `x + 300` fits a u64. -/
theorem div_ceil_300 (x : BoundedNat (2^64)) (hx : x.val + 300 < 2^64) :
    (_root_.U64.div_ceil x (300 : BoundedNat (2^64))).val = (x.val + 299) / 300 ∧
      _root_.U64.div_ceil.aborts x (300 : BoundedNat (2^64)) = .NoAbort := by
  have v300 : (300 : BoundedNat (2^64)).val = 300 := rfl
  have v0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have v1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have hadd : (BoundedNat.add (BoundedNat.div x (300 : BoundedNat (2^64))) (1 : BoundedNat (2^64))).val
      = x.val / 300 + 1 := by
    have := BoundedNat.add_val_of_no_overflow (BoundedNat.div x (300 : BoundedNat (2^64))) (1 : BoundedNat (2^64))
      (by show x.val / 300 + 1 < 2^64; omega)
    exact this
  by_cases h : x.val % 300 = 0
  · constructor
    · simp [_root_.U64.div_ceil, BoundedNat.mod, BoundedNat.div, v300, v0, h]
      omega
    · simp [_root_.U64.div_ceil.aborts, _root_.U64.div_ceil.aborts.cont_0, BoundedNat.mod, v300, v0, h]
  · constructor
    · simp [_root_.U64.div_ceil, BoundedNat.mod, v300, v0, h]
      rw [hadd]
      omega
    · have hno : ¬ (2^64 ≤ x.val / 300 + 1) := by omega
      simp [_root_.U64.div_ceil.aborts, _root_.U64.div_ceil.aborts.cont_0, BoundedNat.mod, BoundedNat.div, v300, v0,
        v1, h]
      omega

/-- A2: `grid_start_s` never aborts and returns `⌈s / 300⌉ · 300` for the clock's second `s`, with no u64
overflow. -/
theorem grid_start_s_value (clock : _root_.Clock.Clock) :
    grid_start_s.aborts clock = .NoAbort ∧ (grid_start_s clock).val = (clockS clock + 299) / 300 * 300 := by
  have v300 : (300 : BoundedNat (2^64)).val = 300 := rfl
  have v1000 : (1000 : BoundedNat (2^64)).val = 1000 := rfl
  have hs := clockS_lt clock
  unfold clockS at hs ⊢
  have hsv : (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64))).val
      = clock.timestamp_ms.val / 1000 := rfl
  obtain ⟨hv, ha⟩ := div_ceil_300 (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64)))
    (by rw [hsv]; omega)
  rw [hsv] at hv
  have hlt : (_root_.U64.div_ceil (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64)))
      (300 : BoundedNat (2^64))).val * (300 : BoundedNat (2^64)).val < 2^64 := by
    rw [hv, v300]; omega
  constructor
  · unfold grid_start_s.aborts
    simp only [_root_.Clock.timestamp_ms.aborts]
    have hd : BoundedNat.div_aborts (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64)) = false := rfl
    simp only [hd, ha, BoundedNat.mul_aborts_eq_false_of_lt _ _ hlt, Bool.false_eq_true, if_false]
  · unfold grid_start_s
    have := BoundedNat.mul_val_of_no_overflow _ _ hlt
    show (BoundedNat.mul _ _).val = _
    rw [show (BoundedNat.mul (_root_.U64.div_ceil (BoundedNat.div (_root_.Clock.timestamp_ms clock)
      (1000 : BoundedNat (2^64))) (300 : BoundedNat (2^64))) (300 : BoundedNat (2^64))).val = _ from this, hv, v300]

/-- A2 as bounds: the grid start is a multiple of 300 in `[s, s + 300)`. -/
theorem grid_start_s_bounds (clock : _root_.Clock.Clock) :
    (grid_start_s clock).val % 300 = 0 ∧ clockS clock ≤ (grid_start_s clock).val ∧
      (grid_start_s clock).val < clockS clock + 300 := by
  rw [(grid_start_s_value clock).2]
  omega

/-- `publics_of` runs `assert_now` first (`action.move:612`): it returns only if `assert_now` does. -/
theorem publics_of_checks_now
    (h_dir_ab : BoundedNat (2^256)) (h_dir_ba : BoundedNat (2^256)) (st_root : BoundedNat (2^256))
    (st_null : BoundedNat (2^256)) (st_leaf : BoundedNat (2^256)) (root_x : BoundedNat (2^256))
    (nulls_x : (List (BoundedNat (2^256)))) (leaves_x : (List (BoundedNat (2^256))))
    (encs_x : (List (List (BoundedNat (2^8))))) (root_y : BoundedNat (2^256))
    (nulls_y : (List (BoundedNat (2^256)))) (leaves_y : (List (BoundedNat (2^256))))
    (encs_y : (List (List (BoundedNat (2^8))))) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256))
    (now_s : BoundedNat (2^64)) (blobs : (List (List (BoundedNat (2^8))))) (clock : _root_.Clock.Clock)
    (slot : BoundedNat (2^256)) (kx : BoundedNat (2^256)) (ky : BoundedNat (2^256))
    (fault_root : BoundedNat (2^256)) (imt_root : BoundedNat (2^256)) (world : World)
    (h : publics_of.aborts
      h_dir_ab h_dir_ba st_root st_null st_leaf root_x nulls_x leaves_x encs_x root_y nulls_y leaves_y encs_y
      delivery h1 now_s blobs clock slot kx ky fault_root imt_root world = .NoAbort) :
    assert_now.aborts now_s clock = .NoAbort := by
  unfold publics_of.aborts at h
  cases hn : assert_now.aborts now_s clock with
  | NoAbort => rfl
  | Aborted c => simp [hn] at h

/-- `checked_publics` ends in `publics_of` (`action.move:543-546`). -/
theorem checked_publics_checks_now
    (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type)
    [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (pool_l : (_root_.essey_v4_pool.Pool.Pool t_tv1)) (pool_c : (_root_.essey_v4_pool.Pool.Pool t_tv0))
    (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (r : _root_.essey_v3_market.Price.Reading)
    (cfg_l : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv1))
    (cfg_c : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (st_root : BoundedNat (2^256))
    (st_null : BoundedNat (2^256)) (st_leaf : BoundedNat (2^256)) (root_l : BoundedNat (2^256))
    (nulls_l : (List (BoundedNat (2^256)))) (leaves_l : (List (BoundedNat (2^256))))
    (encs_l : (List (List (BoundedNat (2^8))))) (root_c : BoundedNat (2^256))
    (nulls_c : (List (BoundedNat (2^256)))) (leaves_c : (List (BoundedNat (2^256))))
    (encs_c : (List (List (BoundedNat (2^8))))) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256))
    (p_down : BoundedNat (2^64)) (p_up_spot : BoundedNat (2^64)) (p_up_ema : BoundedNat (2^64))
    (now_s : BoundedNat (2^64)) (blobs : (List (List (BoundedNat (2^8))))) (clock : _root_.Clock.Clock)
    (slot : BoundedNat (2^256)) (kx : BoundedNat (2^256)) (ky : BoundedNat (2^256)) (imt_root : BoundedNat (2^256))
    (world : World)
    (h : checked_publics.aborts
      t_tv0 t_tv1 pool_l pool_c m r cfg_l cfg_c st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c
      nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock slot kx ky imt_root
      world = .NoAbort) :
    assert_now.aborts now_s clock = .NoAbort := by
  unfold checked_publics.aborts at h
  simp only at h
  split at h
  · split at h
    · exact publics_of_checks_now _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    · cases h
  · cases h

/-- L2.26 at the entry: an `act` that returns has passed `assert_now` on its `now_s` and clock. -/
theorem act_checks_now
    (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type)
    [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (book : (Mutation _root_.essey_v4.State_book.StateBook))
    (pool_l : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv1))))
    (pool_c : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0))))
    (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (r : _root_.essey_v3_market.Price.Reading)
    (cfg_l : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv1))
    (cfg_c : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0))
    (pass : _root_.essey_v4_membership.Membership.Membership) (proof : (List (BoundedNat (2^8))))
    (st_root : BoundedNat (2^256)) (st_null : BoundedNat (2^256)) (st_leaf : BoundedNat (2^256))
    (root_l : BoundedNat (2^256)) (nulls_l : (List (BoundedNat (2^256)))) (leaves_l : (List (BoundedNat (2^256))))
    (encs_l : (List (List (BoundedNat (2^8))))) (root_c : BoundedNat (2^256))
    (nulls_c : (List (BoundedNat (2^256)))) (leaves_c : (List (BoundedNat (2^256))))
    (encs_c : (List (List (BoundedNat (2^8))))) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256))
    (p_down : BoundedNat (2^64)) (p_up_spot : BoundedNat (2^64)) (p_up_ema : BoundedNat (2^64))
    (now_s : BoundedNat (2^64)) (blobs : (List (List (BoundedNat (2^8))))) (clock : _root_.Clock.Clock)
    (world : World)
    (h : act.aborts
      t_tv0 t_tv1 book pool_l pool_c m r cfg_l cfg_c pass proof st_root st_null st_leaf root_l nulls_l leaves_l
      encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock world = .NoAbort) :
    assert_now.aborts now_s clock = .NoAbort := by
  unfold act.aborts at h
  split at h
  · split at h
    · simp only at h
      split at h
      · exact checked_publics_checks_now _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
      · cases h
    · cases h
  · cases h

end Proofs.TimeGrid
