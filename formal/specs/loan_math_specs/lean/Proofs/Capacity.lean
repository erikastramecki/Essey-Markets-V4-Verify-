import essey_v4.Unpriced
import Proofs.NatBool

/-! A4 and A6 over the generated models of `pool.move` (`room_for` :992-996, `assert_new_business_room` :604-606) and
`unpriced.move` (`assert_open` :30-32, `in_reserve` :67-70). A pool reads its active tree through a dynamic field
once it has rolled (`pool.move:1028-1030`), and that read aborts when the field is absent, so the abort statements
carry the hypothesis that `active` reads without abort. -/
namespace Proofs.Capacity

open essey_v4_pool.Pool essey_v4.Unpriced Proofs.NatBool

set_option linter.unusedSimpArgs false

theorem v2 : (2 : BoundedNat (2^128)).val = 2 := rfl

/-- `next + 2·reserved + 2·pairs + keep` in u128 for u64-sized inputs: the value, and no step overflows. -/
theorem cap_sum (n keep : BoundedNat (2^64)) (ra ip : BoundedNat (2^128)) (hra : ra.val < 2^64)
    (hip : ip.val < 2^64) :
    (BoundedNat.add (BoundedNat.add (BoundedNat.add (BoundedNat.convert n : BoundedNat (2^128))
        (BoundedNat.mul (2 : BoundedNat (2^128)) ra)) (BoundedNat.mul (2 : BoundedNat (2^128)) ip))
        (BoundedNat.convert keep : BoundedNat (2^128))).val = n.val + 2 * ra.val + 2 * ip.val + keep.val ∧
      BoundedNat.mul_aborts (2 : BoundedNat (2^128)) ra = false ∧
      BoundedNat.add_aborts (BoundedNat.convert n : BoundedNat (2^128))
        (BoundedNat.mul (2 : BoundedNat (2^128)) ra) = false ∧
      BoundedNat.mul_aborts (2 : BoundedNat (2^128)) ip = false ∧
      BoundedNat.add_aborts (BoundedNat.add (BoundedNat.convert n : BoundedNat (2^128))
        (BoundedNat.mul (2 : BoundedNat (2^128)) ra)) (BoundedNat.mul (2 : BoundedNat (2^128)) ip) = false ∧
      BoundedNat.add_aborts (BoundedNat.add (BoundedNat.add (BoundedNat.convert n : BoundedNat (2^128))
        (BoundedNat.mul (2 : BoundedNat (2^128)) ra)) (BoundedNat.mul (2 : BoundedNat (2^128)) ip))
        (BoundedNat.convert keep : BoundedNat (2^128)) = false := by
  have hn := n.property
  have hk := keep.property
  have hc : (BoundedNat.convert n : BoundedNat (2^128)).val = n.val := conv_val n (by omega)
  have hkv : (BoundedNat.convert keep : BoundedNat (2^128)).val = keep.val := conv_val keep (by omega)
  have hm1 : (BoundedNat.mul (2 : BoundedNat (2^128)) ra).val = 2 * ra.val := by
    have := mul_val (2 : BoundedNat (2^128)) ra (by rw [v2]; omega)
    rw [v2] at this
    exact this
  have hm2 : (BoundedNat.mul (2 : BoundedNat (2^128)) ip).val = 2 * ip.val := by
    have := mul_val (2 : BoundedNat (2^128)) ip (by rw [v2]; omega)
    rw [v2] at this
    exact this
  have hs1 : (BoundedNat.add (BoundedNat.convert n : BoundedNat (2^128))
      (BoundedNat.mul (2 : BoundedNat (2^128)) ra)).val = n.val + 2 * ra.val := by
    have := add_val (BoundedNat.convert n : BoundedNat (2^128)) (BoundedNat.mul (2 : BoundedNat (2^128)) ra)
      (by rw [hc, hm1]; omega)
    rw [hc, hm1] at this
    exact this
  have hs2 : (BoundedNat.add (BoundedNat.add (BoundedNat.convert n : BoundedNat (2^128))
      (BoundedNat.mul (2 : BoundedNat (2^128)) ra)) (BoundedNat.mul (2 : BoundedNat (2^128)) ip)).val
      = n.val + 2 * ra.val + 2 * ip.val := by
    have := add_val (BoundedNat.add (BoundedNat.convert n : BoundedNat (2^128))
      (BoundedNat.mul (2 : BoundedNat (2^128)) ra)) (BoundedNat.mul (2 : BoundedNat (2^128)) ip)
      (by rw [hs1, hm2]; omega)
    rw [hs1, hm2] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := add_val (BoundedNat.add (BoundedNat.add (BoundedNat.convert n : BoundedNat (2^128))
      (BoundedNat.mul (2 : BoundedNat (2^128)) ra)) (BoundedNat.mul (2 : BoundedNat (2^128)) ip))
      (BoundedNat.convert keep : BoundedNat (2^128)) (by rw [hs2, hkv]; omega)
    rw [hs2, hkv] at this
    exact this
  · exact BoundedNat.mul_aborts_eq_false_of_lt _ _ (by rw [v2]; omega)
  · show (!Nat.blt _ _) = false
    rw [nat_blt_eq_true (by rw [hc, hm1]; omega)]
    rfl
  · exact BoundedNat.mul_aborts_eq_false_of_lt _ _ (by rw [v2]; omega)
  · show (!Nat.blt _ _) = false
    rw [nat_blt_eq_true (by rw [hs1, hm2]; omega)]
    rfl
  · show (!Nat.blt _ _) = false
    rw [nat_blt_eq_true (by rw [hs2, hkv]; omega)]
    rfl

/-- The same sum as a spec writes it, with the reserve as the u128 literal 64. -/
theorem spec_sum (n : BoundedNat (2^64)) (ra ip : BoundedNat (2^128)) (hra : ra.val < 2^64) (hip : ip.val < 2^64) :
    (BoundedNat.add (BoundedNat.add (BoundedNat.add (BoundedNat.convert n : BoundedNat (2^128))
        (BoundedNat.mul (2 : BoundedNat (2^128)) ra)) (BoundedNat.mul (2 : BoundedNat (2^128)) ip))
        (64 : BoundedNat (2^128))).val = n.val + 2 * ra.val + 2 * ip.val + 64 := by
  have hn := n.property
  obtain ⟨h0, _⟩ := cap_sum n (0 : BoundedNat (2^64)) ra ip hra hip
  have hz : (BoundedNat.convert (0 : BoundedNat (2^64)) : BoundedNat (2^128)).val = 0 := conv_val _ (by decide)
  have hs2 : (BoundedNat.add (BoundedNat.add (BoundedNat.convert n : BoundedNat (2^128))
      (BoundedNat.mul (2 : BoundedNat (2^128)) ra)) (BoundedNat.mul (2 : BoundedNat (2^128)) ip)).val
      = n.val + 2 * ra.val + 2 * ip.val := by
    have hx : (0 : BoundedNat (2^64)).val = 0 := rfl
    have hadd : ∀ x y : BoundedNat (2^128), y.val = 0 → (BoundedNat.add x y).val = x.val := by
      intro x y hy
      have := add_val x y (by rw [hy]; exact x.property)
      rw [hy] at this
      exact this
    rw [hadd _ _ hz, hx] at h0
    exact h0
  have v64 : (64 : BoundedNat (2^128)).val = 64 := rfl
  have := add_val (BoundedNat.add (BoundedNat.add (BoundedNat.convert n : BoundedNat (2^128))
    (BoundedNat.mul (2 : BoundedNat (2^128)) ra)) (BoundedNat.mul (2 : BoundedNat (2^128)) ip))
    (64 : BoundedNat (2^128)) (by rw [hs2, v64]; omega)
  rw [hs2, v64] at this
  exact this

section

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

theorem tree_no_world (p : Pool t) (world : World) : (tree_no t p world).2 = world := by
  unfold tree_no
  simp [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]
  split <;> rfl

theorem active_world (p : Pool t) (world : World) : (active t p world).2 = world := by
  unfold active
  have h := tree_no_world t p world
  rcases hT : tree_no t p world with ⟨n, w1⟩
  rw [hT] at h
  simp only at h
  subst h
  simp [_root_.Dynamic_field.borrow]
  split <;> rfl

/-- The active tree's next leaf index, as `pool::next_index` (`pool.move:657`) reads it. -/
def nextIdx (p : Pool t) (world : World) : Nat :=
  (_root_.essey_v4_pool.Merkle_tree.next_index (active t p world).1).val

/-- Leaves held or owed once `pairs` more pairs are in: inserted leaves, two per reserved pair, two per new pair. -/
def leavesAfter (p : Pool t) (pairs : Nat) (world : World) : Nat :=
  nextIdx t p world + 2 * p.reserved_pairs.val + 2 * pairs

theorem next_index_eq (p : Pool t) (world : World) :
    next_index t p world = (_root_.essey_v4_pool.Merkle_tree.next_index (active t p world).1, world) := by
  unfold next_index
  have h := active_world t p world
  rcases hT : active t p world with ⟨a, w1⟩
  rw [hT] at h
  simp only at h
  subst h
  rfl

/-- A4: `room_for` computes `next + 2·reserved_after + 2·insert_pairs + keep ≤ 2^20`, with `keep` 64 for new business
and 0 otherwise, for every u64-sized `reserved_after` and `insert_pairs`. -/
theorem room_for_value (p : Pool t) (ra ip : BoundedNat (2^128)) (nb : Bool) (world : World)
    (hra : ra.val < 2^64) (hip : ip.val < 2^64) :
    (room_for t p ra ip nb world).1 =
      decide (nextIdx t p world + 2 * ra.val + 2 * ip.val + (if nb then 64 else 0) ≤ 1048576) := by
  have hcap : (BoundedNat.convert large_uint_u64_1048576 : BoundedNat (2^128)).val = 1048576 := by
    rw [conv_val _ (by rw [large_uint_u64_1048576_val]; omega), large_uint_u64_1048576_val]
  have hkeep : (if nb then (64 : BoundedNat (2^64)) else (0 : BoundedNat (2^64))).val = if nb then 64 else 0 := by
    cases nb <;> rfl
  unfold room_for nextIdx
  rcases hT : active t p world with ⟨a, w1⟩
  obtain ⟨hs, _⟩ := cap_sum (_root_.essey_v4_pool.Merkle_tree.next_index a)
    (if nb then (64 : BoundedNat (2^64)) else (0 : BoundedNat (2^64))) ra ip hra hip
  show Nat.ble _ _ = _
  rw [hs, hcap, hkeep, ble_eq_decide]

/-- A4: the u128 sum in `room_for` does not overflow for u64-sized inputs, so `room_for` aborts only if reading the
active tree does. -/
theorem room_for_aborts_eq (p : Pool t) (ra ip : BoundedNat (2^128)) (nb : Bool) (world : World)
    (hra : ra.val < 2^64) (hip : ip.val < 2^64) :
    room_for.aborts t p ra ip nb world = active.aborts t p world := by
  unfold room_for.aborts
  cases ha : active.aborts t p world with
  | Aborted c => rfl
  | NoAbort =>
    rcases hT : active t p world with ⟨a, w1⟩
    obtain ⟨_, h1, h2, h3, h4, h5⟩ := cap_sum (_root_.essey_v4_pool.Merkle_tree.next_index a)
      (if nb then (64 : BoundedNat (2^64)) else (0 : BoundedNat (2^64))) ra ip hra hip
    simp [_root_.essey_v4_pool.Merkle_tree.next_index.aborts, h1, h2, h3, h4, h5]

theorem conv_u64 (x : BoundedNat (2^64)) : (BoundedNat.convert x : BoundedNat (2^128)).val = x.val :=
  conv_val x (by have := x.property; omega)

theorem conv_u64_lt (x : BoundedNat (2^64)) : (BoundedNat.convert x : BoundedNat (2^128)).val < 2^64 := by
  rw [conv_u64]
  exact x.property

/-- A4: `assert_new_business_room(p, pairs)` as one expression. With the active tree readable it returns exactly
when `next + 2·reserved_pairs + 2·pairs + 64 ≤ 2^20` and aborts 41007 (`E_CAPACITY`) otherwise. -/
theorem assert_new_business_room_aborts_eq (p : Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    assert_new_business_room.aborts t p pairs world =
      match active.aborts t p world with
      | .NoAbort =>
        if leavesAfter t p pairs.val world + 64 ≤ 1048576 then .NoAbort
        else .Aborted { code := large_uint_u64_41007 }
      | .Aborted c => .Aborted c := by
  unfold assert_new_business_room.aborts leavesAfter
  dsimp only
  rw [room_for_aborts_eq t p _ _ true world (conv_u64_lt _) (conv_u64_lt _)]
  cases ha : active.aborts t p world with
  | Aborted c => rfl
  | NoAbort =>
    have hv := room_for_value t p (BoundedNat.convert p.reserved_pairs) (BoundedNat.convert pairs) true world
      (conv_u64_lt _) (conv_u64_lt _)
    rw [conv_u64, conv_u64] at hv
    rcases hR : room_for t p (BoundedNat.convert p.reserved_pairs) (BoundedNat.convert pairs) true world
      with ⟨b, w1⟩
    rw [hR] at hv
    simp only at hv
    subst hv
    by_cases hf : nextIdx t p world + 2 * p.reserved_pairs.val + 2 * pairs.val + 64 ≤ 1048576
    · simp [hf]
    · simp [hf]

/-- A4: with the active tree readable, `assert_new_business_room` returns exactly when the new pairs and the
64-leaf heartbeat reserve fit under 2^20 leaves. -/
theorem assert_new_business_room_returns_iff (p : Pool t) (pairs : BoundedNat (2^64)) (world : World)
    (ha : active.aborts t p world = .NoAbort) :
    assert_new_business_room.aborts t p pairs world = .NoAbort ↔ leavesAfter t p pairs.val world + 64 ≤ 1048576 := by
  rw [assert_new_business_room_aborts_eq, ha]
  by_cases hf : leavesAfter t p pairs.val world + 64 ≤ 1048576
  · simp [hf]
  · simp [hf]

/-- A returning `assert_new_business_room` read the active tree and found room. -/
theorem assert_new_business_room_returned (p : Pool t) (pairs : BoundedNat (2^64)) (world : World)
    (h : assert_new_business_room.aborts t p pairs world = .NoAbort) :
    active.aborts t p world = .NoAbort ∧ leavesAfter t p pairs.val world + 64 ≤ 1048576 := by
  rw [assert_new_business_room_aborts_eq] at h
  cases ha : active.aborts t p world with
  | Aborted c =>
    rw [ha] at h
    cases h
  | NoAbort =>
    rw [ha] at h
    refine ⟨rfl, ?_⟩
    by_cases hf : leavesAfter t p pairs.val world + 64 ≤ 1048576
    · exact hf
    · simp [hf] at h

/-- A4: `unpriced::in_reserve` computes `next + 2·reserved_pairs + 2·pairs + 64 > 2^20`. -/
theorem in_reserve_value (p : Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    (in_reserve t p pairs world).1 = decide (1048576 < leavesAfter t p pairs.val world + 64) := by
  have hcap : (BoundedNat.convert cap_leaves : BoundedNat (2^128)).val = 1048576 := by
    unfold cap_leaves
    rw [conv_val _ (by rw [large_uint_u64_1048576_val]; omega), large_uint_u64_1048576_val]
  have hres : (heartbeat_reserve).val = 64 := rfl
  unfold in_reserve leavesAfter nextIdx
  rw [next_index_eq]
  obtain ⟨hs, _⟩ := cap_sum (_root_.essey_v4_pool.Merkle_tree.next_index (active t p world).1) heartbeat_reserve
    (BoundedNat.convert (reserved_pairs t p)) (BoundedNat.convert pairs) (conv_u64_lt _) (conv_u64_lt _)
  rw [conv_u64, conv_u64, hres] at hs
  show Nat.blt _ _ = _
  rw [hs, hcap, blt_eq_decide]
  rfl

theorem in_reserve_world (p : Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    (in_reserve t p pairs world).2 = world := by
  unfold in_reserve
  rw [next_index_eq]

/-- `in_reserve` aborts only if reading the active tree does: its u128 sum does not overflow. -/
theorem in_reserve_aborts_eq (p : Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    in_reserve.aborts t p pairs world = active.aborts t p world := by
  unfold in_reserve.aborts next_index.aborts
  cases ha : active.aborts t p world with
  | Aborted c => rfl
  | NoAbort =>
    rw [next_index_eq]
    obtain ⟨_, h1, h2, h3, h4, h5⟩ := cap_sum (_root_.essey_v4_pool.Merkle_tree.next_index (active t p world).1)
      heartbeat_reserve (BoundedNat.convert (reserved_pairs t p)) (BoundedNat.convert pairs) (conv_u64_lt _)
      (conv_u64_lt _)
    simp [_root_.essey_v4_pool.Merkle_tree.next_index.aborts, h1, h2, h3, h4, h5]

/-- A4: `in_reserve(p, pairs)` is the negation of `room_for(p, reserved_pairs, pairs, true)`. -/
theorem in_reserve_eq_not_room_for (p : Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    (in_reserve t p pairs world).1 =
      !(room_for t p (BoundedNat.convert p.reserved_pairs) (BoundedNat.convert pairs) true world).1 := by
  rw [in_reserve_value, room_for_value t p _ _ true world (conv_u64_lt _) (conv_u64_lt _), conv_u64, conv_u64]
  unfold leavesAfter
  by_cases hf : nextIdx t p world + 2 * p.reserved_pairs.val + 2 * pairs.val + 64 ≤ 1048576
  · simp [hf, Nat.not_lt.mpr hf]
  · simp [hf, Nat.lt_of_not_le hf]

/-- A4: with the active tree readable, the pool is in its reserve exactly when the priced lane's
`assert_new_business_room` would refuse the same pairs. -/
theorem in_reserve_iff_priced_refused (p : Pool t) (pairs : BoundedNat (2^64)) (world : World)
    (ha : active.aborts t p world = .NoAbort) :
    (in_reserve t p pairs world).1 = true ↔ assert_new_business_room.aborts t p pairs world ≠ .NoAbort := by
  rw [in_reserve_value, Ne, assert_new_business_room_returns_iff t p pairs world ha]
  simp
  omega

/-- A6: `assert_open` as one expression. With the feed down it returns; otherwise, with the active tree readable,
it returns exactly when the pool is in its reserve and aborts 47081 (`E_LANE_CLOSED`) when it is not. -/
theorem assert_open_aborts_eq (feed_down : Bool) (p : Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    assert_open.aborts t feed_down p pairs world =
      if feed_down then .NoAbort
      else match active.aborts t p world with
        | .NoAbort =>
          if (in_reserve t p pairs world).1 then .NoAbort else .Aborted { code := large_uint_u64_47081 }
        | .Aborted c => .Aborted c := by
  unfold assert_open.aborts assert_open.aborts.cont_0
  rw [in_reserve_aborts_eq]
  cases feed_down with
  | true => rfl
  | false =>
    cases ha : active.aborts t p world with
    | Aborted c => rfl
    | NoAbort =>
      rcases hR : in_reserve t p pairs world with ⟨b, w1⟩
      cases b <;> rfl

/-- A6: with the active tree readable, `assert_open` returns exactly when the feed is down or the collateral pool
is in its reserve. -/
theorem assert_open_returns_iff (feed_down : Bool) (p : Pool t) (pairs : BoundedNat (2^64)) (world : World)
    (ha : active.aborts t p world = .NoAbort) :
    assert_open.aborts t feed_down p pairs world = .NoAbort ↔
      feed_down = true ∨ (in_reserve t p pairs world).1 = true := by
  rw [assert_open_aborts_eq, ha]
  cases feed_down <;> cases (in_reserve t p pairs world).1 <;> simp

/-- A returning `assert_open` had the feed down or found the pool in its reserve. -/
theorem assert_open_returned (feed_down : Bool) (p : Pool t) (pairs : BoundedNat (2^64)) (world : World)
    (h : assert_open.aborts t feed_down p pairs world = .NoAbort) :
    feed_down = true ∨ (in_reserve t p pairs world).1 = true := by
  rw [assert_open_aborts_eq] at h
  cases feed_down with
  | true => exact Or.inl rfl
  | false =>
    cases ha : active.aborts t p world with
    | Aborted c =>
      rw [ha] at h
      simp at h
    | NoAbort =>
      rw [ha] at h
      cases hb : (in_reserve t p pairs world).1 with
      | true => exact Or.inr rfl
      | false =>
        rw [hb] at h
        simp at h

theorem assert_open_world (feed_down : Bool) (p : Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    assert_open t feed_down p pairs world = world := by
  unfold assert_open
  cases feed_down with
  | true => rfl
  | false =>
    have hw := in_reserve_world t p pairs world
    rcases hR : in_reserve t p pairs world with ⟨b, w1⟩
    rw [hR] at hw
    simp only at hw
    subst hw
    cases b <;> rfl

end

end Proofs.Capacity
