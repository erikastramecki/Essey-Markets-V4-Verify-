import Proofs.PriceFacts
import essey_v4.Unpriced
import essey_v3_oracle_pyth.Pyth_oracle

/-! The unpriced door against the readers it mirrors: `unpriced::refused` is the negation of `price::new`'s
acceptance rule, so `standin_down` is true exactly when `standin_oracle::read` would abort; and `in_reserve` is the
negation of the pool's new-business room check. -/
namespace Proofs.DoorFacts

open Proofs.PriceFacts essey_v4 essey_v3_market essey_v3_oracle_local

theorem wide_eq (m c : BoundedNat (2^64)) : Unpriced.wide m c = decide (m.val < c.val * 100) := by
  have hm := m.property
  have hc := c.property
  have h100 : (BoundedNat.convert Price.max_conf_bps : BoundedNat (2^128)).val = 100 := by
    rw [c128]; rfl
  have h1 : (BoundedNat.mul (BoundedNat.convert c : BoundedNat (2^128)) Unpriced.large_uint_u128_10000).val
      = c.val * 10000 := by
    rw [mul128 _ _ (by rw [c128, Unpriced.large_uint_u128_10000_val]; omega), c128,
      Unpriced.large_uint_u128_10000_val]
  have h2 : (BoundedNat.mul (BoundedNat.convert m : BoundedNat (2^128))
      (BoundedNat.convert Price.max_conf_bps : BoundedNat (2^128))).val = m.val * 100 := by
    rw [mul128 _ _ (by rw [c128, h100]; omega), c128, h100]
  unfold Unpriced.wide
  simp only [bn_gt_decide_lt, h1, h2]
  apply decide_eq_decide.mpr
  omega

theorem wide_no_abort (m c : BoundedNat (2^64)) : Unpriced.wide.aborts m c = .NoAbort := by
  have hm := m.property
  have hc := c.property
  have h100 : (BoundedNat.convert Price.max_conf_bps : BoundedNat (2^128)).val = 100 := by
    rw [c128]; rfl
  unfold Unpriced.wide.aborts
  simp only [BoundedNat.mul_aborts_eq_false_of_lt _ _
      (show (BoundedNat.convert c : BoundedNat (2^128)).val * Unpriced.large_uint_u128_10000.val < 2^128 by
        rw [c128, Unpriced.large_uint_u128_10000_val]; omega),
    BoundedNat.mul_aborts_eq_false_of_lt _ _
      (show (BoundedNat.convert m : BoundedNat (2^128)).val *
        (BoundedNat.convert Price.max_conf_bps : BoundedNat (2^128)).val < 2^128 by rw [c128, h100]; omega),
    Price.max_conf_bps.aborts, Bool.false_eq_true, if_false]

theorem diff_gt_300 (a b : BoundedNat (2^64)) :
    BoundedNat.gt (_root_.U64.diff a b) Price.max_age_s
      = decide (¬ (a.val ≤ b.val + 300 ∧ b.val ≤ a.val + 300)) := by
  have h300 : Price.max_age_s.val = 300 := rfl
  unfold _root_.U64.diff
  simp only [bn_gt_decide_lt, h300]
  by_cases h : b.val < a.val
  · simp only [h, decide_true, if_true]
    apply decide_eq_decide.mpr
    show 300 < a.val - b.val ↔ _
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    apply decide_eq_decide.mpr
    show 300 < b.val - a.val ↔ _
    omega

/-- `unpriced::refused` is true exactly when `price::new` would abort on the same arguments and clock. -/
theorem refused_iff (sn : Bool) (s sc sp : BoundedNat (2^64)) (en : Bool) (e ec ep : BoundedNat (2^64))
    (xn : Bool) (x : BoundedNat (2^64)) (clock : _root_.Clock.Clock) :
    Unpriced.refused sn s sc sp en e ec ep xn x clock = true ↔
      ¬ Accepts sn s.val sc.val sp.val en e.val ec.val ep.val xn x.val
        ((_root_.Clock.timestamp_ms clock).val / 1000) := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h18 : Price.max_expo.val = 18 := rfl
  have hnow : (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64))).val
      = (_root_.Clock.timestamp_ms clock).val / 1000 := rfl
  unfold Accepts Unpriced.refused
  simp only [wide_eq, diff_gt_300]
  simp only [bn_eq_decide, bn_gt_decide_lt, h0, h18, hnow]
  cases sn <;> cases en <;> cases xn <;> simp
  all_goals (repeat' split)
  all_goals first
    | omega
    | (simp_all; done)
    | (simp_all; omega)

theorem refused_no_abort (sn : Bool) (s sc sp : BoundedNat (2^64)) (en : Bool) (e ec ep : BoundedNat (2^64))
    (xn : Bool) (x : BoundedNat (2^64)) (clock : _root_.Clock.Clock) :
    Unpriced.refused.aborts sn s sc sp en e ec ep xn x clock = .NoAbort := by
  have hdiv : ∀ a : BoundedNat (2^64), BoundedNat.div_aborts a (1000 : BoundedNat (2^64)) = false := fun _ => rfl
  unfold Unpriced.refused.aborts Unpriced.refused.aborts.cont_0 Unpriced.refused.aborts.cont_0.cont_0
  simp only [_root_.Clock.timestamp_ms.aborts, hdiv, diff_no_abort, wide_no_abort, Price.max_age_s.aborts,
    Price.max_expo.aborts, Bool.false_eq_true, if_false]
  repeat' split
  all_goals rfl

/-- `unpriced::standin_down` aborts only on a market that is not bound to this stand-in object. -/
theorem standin_down_returns_iff (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1] (m : Market.Market t0 t1)
    (obj : Standin.PriceInfoObject) (clock : _root_.Clock.Clock) :
    Unpriced.standin_down.aborts t0 t1 m obj clock = .NoAbort ↔
      (m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) Standin_oracle.StandinOracle ∧
        m.feed_id = _root_.Object.id Standin.PriceInfoObject obj) := by
  unfold Unpriced.standin_down.aborts Unpriced.standin_down.aborts.cont_0
  simp only [Market.oracle_of.aborts, Market.oracle_of, Standin.price_info.aborts, Standin.spot.aborts,
    Standin.ema.aborts, Standin.is_negative.aborts, Standin.magnitude.aborts, Standin.conf.aborts,
    Standin.timestamp.aborts, Standin.expo_negative.aborts, Standin.expo_magnitude.aborts, refused_no_abort]
  by_cases h1 : m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) Standin_oracle.StandinOracle <;>
    by_cases h2 : m.feed_id = _root_.Object.id Standin.PriceInfoObject obj <;> simp [h1, h2]

/-- On its own market, `standin_down` is true exactly when the stored feed is not accepted at the clock. -/
theorem standin_down_iff (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1] (m : Market.Market t0 t1)
    (obj : Standin.PriceInfoObject) (clock : _root_.Clock.Clock)
    (h : Unpriced.standin_down.aborts t0 t1 m obj clock = .NoAbort) :
    Unpriced.standin_down t0 t1 m obj clock = true ↔
      ¬ StandinAccepts obj ((_root_.Clock.timestamp_ms clock).val / 1000) := by
  obtain ⟨h1, h2⟩ := (standin_down_returns_iff t0 t1 m obj clock).mp h
  unfold Unpriced.standin_down StandinAccepts
  simp only [Market.oracle_of, h1, h2, beq_self_eq_true, if_true]
  exact refused_iff _ _ _ _ _ _ _ _ _ _ _

/-- A5 on a stand-in market: where `standin_down` returns, it is true exactly when the market's reader,
`standin_oracle::read`, would abort on the same object and clock. -/
theorem standin_down_iff_reader_aborts (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1] (m : Market.Market t0 t1)
    (obj : Standin.PriceInfoObject) (clock : _root_.Clock.Clock)
    (h : Unpriced.standin_down.aborts t0 t1 m obj clock = .NoAbort) :
    Unpriced.standin_down t0 t1 m obj clock = true ↔ Standin_oracle.read.aborts obj clock ≠ .NoAbort :=
  (standin_down_iff t0 t1 m obj clock h).trans (not_congr (standin_read_returns_iff obj clock).symm)

/-- The reserve test in plain numbers: the leaves already used, twice the reserved pairs and twice the new pairs
leave fewer than 64 of the tree's 2^20 leaves free. -/
def InReserve (next reserved pairs : Nat) : Prop := next + 2 * reserved + 2 * pairs + 64 > 1048576

instance (a b c : Nat) : Decidable (InReserve a b c) := by unfold InReserve; exact inferInstance

section reserve

open essey_v4_pool

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

theorem tree_no_world (p : Pool.Pool t) (world : World) : (Pool.tree_no t p world).2 = world := by
  unfold Pool.tree_no
  simp [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]
  split <;> rfl

theorem active_world (p : Pool.Pool t) (world : World) : (Pool.active t p world).2 = world := by
  unfold Pool.active
  have h := tree_no_world t p world
  rcases hT : Pool.tree_no t p world with ⟨n, w1⟩
  rw [hT] at h
  simp only at h
  subst h
  simp [_root_.Dynamic_field.borrow]
  split <;> rfl

theorem two_mul_val (r : BoundedNat (2^64)) :
    (BoundedNat.mul (2 : BoundedNat (2^128)) (BoundedNat.convert r : BoundedNat (2^128))).val = 2 * r.val := by
  have hr := r.property
  have h2 : (2 : BoundedNat (2^128)).val = 2 := rfl
  rw [mul128 _ _ (by rw [h2, c128]; omega), h2, c128]

theorem two_mul_no_abort (r : BoundedNat (2^64)) :
    BoundedNat.mul_aborts (2 : BoundedNat (2^128)) (BoundedNat.convert r : BoundedNat (2^128)) = false := by
  have hr := r.property
  have h2 : (2 : BoundedNat (2^128)).val = 2 := rfl
  exact BoundedNat.mul_aborts_eq_false_of_lt _ _ (by rw [h2, c128]; omega)

theorem sum1_val (a r : BoundedNat (2^64)) :
    (BoundedNat.add (BoundedNat.convert a : BoundedNat (2^128))
      (BoundedNat.mul (2 : BoundedNat (2^128)) (BoundedNat.convert r))).val = a.val + 2 * r.val := by
  have ha := a.property
  have hr := r.property
  rw [add128 _ _ (by rw [c128, two_mul_val]; omega), c128, two_mul_val]

theorem sum1_no_abort (a r : BoundedNat (2^64)) :
    BoundedNat.add_aborts (BoundedNat.convert a : BoundedNat (2^128))
      (BoundedNat.mul (2 : BoundedNat (2^128)) (BoundedNat.convert r)) = false := by
  have ha := a.property
  have hr := r.property
  exact (bn_add_aborts_eq_false_iff _ _).mpr (by rw [c128, two_mul_val]; omega)

theorem sum2_val (a r q : BoundedNat (2^64)) :
    (BoundedNat.add (BoundedNat.add (BoundedNat.convert a : BoundedNat (2^128))
      (BoundedNat.mul (2 : BoundedNat (2^128)) (BoundedNat.convert r)))
      (BoundedNat.mul (2 : BoundedNat (2^128)) (BoundedNat.convert q))).val = a.val + 2 * r.val + 2 * q.val := by
  have ha := a.property
  have hr := r.property
  have hq := q.property
  rw [add128 _ _ (by rw [sum1_val, two_mul_val]; omega), sum1_val, two_mul_val]

theorem sum2_no_abort (a r q : BoundedNat (2^64)) :
    BoundedNat.add_aborts (BoundedNat.add (BoundedNat.convert a : BoundedNat (2^128))
      (BoundedNat.mul (2 : BoundedNat (2^128)) (BoundedNat.convert r)))
      (BoundedNat.mul (2 : BoundedNat (2^128)) (BoundedNat.convert q)) = false := by
  have ha := a.property
  have hr := r.property
  have hq := q.property
  exact (bn_add_aborts_eq_false_iff _ _).mpr (by rw [sum1_val, two_mul_val]; omega)

theorem sum3_val (a r q : BoundedNat (2^64)) (k : BoundedNat (2^128)) (hk : k.val = 64) :
    (BoundedNat.add (BoundedNat.add (BoundedNat.add (BoundedNat.convert a : BoundedNat (2^128))
      (BoundedNat.mul (2 : BoundedNat (2^128)) (BoundedNat.convert r)))
      (BoundedNat.mul (2 : BoundedNat (2^128)) (BoundedNat.convert q))) k).val
      = a.val + 2 * r.val + 2 * q.val + 64 := by
  have ha := a.property
  have hr := r.property
  have hq := q.property
  rw [add128 _ _ (by rw [sum2_val, hk]; omega), sum2_val, hk]

theorem sum3_no_abort (a r q : BoundedNat (2^64)) (k : BoundedNat (2^128)) (hk : k.val = 64) :
    BoundedNat.add_aborts (BoundedNat.add (BoundedNat.add (BoundedNat.convert a : BoundedNat (2^128))
      (BoundedNat.mul (2 : BoundedNat (2^128)) (BoundedNat.convert r)))
      (BoundedNat.mul (2 : BoundedNat (2^128)) (BoundedNat.convert q))) k = false := by
  have ha := a.property
  have hr := r.property
  have hq := q.property
  exact (bn_add_aborts_eq_false_iff _ _).mpr (by rw [sum2_val, hk]; omega)

theorem reserve_k : (BoundedNat.convert Pool.heartbeat_reserve : BoundedNat (2^128)).val = 64 := by
  rw [c128]; rfl

theorem cap_val : (BoundedNat.convert Pool.cap_leaves : BoundedNat (2^128)).val = 1048576 := by
  rw [c128]
  show Pool.large_uint_u64_1048576.val = 1048576
  exact Pool.large_uint_u64_1048576_val

theorem next_index_world (p : Pool.Pool t) (world : World) : (Pool.next_index t p world).2 = world := by
  unfold Pool.next_index
  exact active_world t p world

/-- `unpriced::in_reserve` is the reserve test on the pool's own counters. -/
theorem in_reserve_fst (p : Pool.Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    (Unpriced.in_reserve t p pairs world).1 =
      decide (InReserve (Pool.next_index t p world).1.val p.reserved_pairs.val pairs.val) := by
  unfold Unpriced.in_reserve InReserve
  simp only [bn_gt_decide_lt, sum3_val _ _ _ _ reserve_k, cap_val, Pool.reserved_pairs]
  apply decide_eq_decide.mpr
  omega

theorem in_reserve_world (p : Pool.Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    (Unpriced.in_reserve t p pairs world).2 = world := by
  unfold Unpriced.in_reserve
  exact next_index_world t p world

/-- The arithmetic of `in_reserve` cannot abort: it aborts only where reading the pool's tree does. -/
theorem in_reserve_aborts_eq (p : Pool.Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    Unpriced.in_reserve.aborts t p pairs world = Pool.next_index.aborts t p world := by
  unfold Unpriced.in_reserve.aborts
  cases h : Pool.next_index.aborts t p world with
  | Aborted c => rfl
  | NoAbort =>
    simp only [Pool.reserved_pairs.aborts, two_mul_no_abort, sum1_no_abort, sum2_no_abort,
      sum3_no_abort _ _ _ _ reserve_k, Pool.heartbeat_reserve.aborts, Pool.cap_leaves.aborts, Bool.false_eq_true,
      if_false]

theorem next_index_aborts_eq (p : Pool.Pool t) (world : World) :
    Pool.next_index.aborts t p world = Pool.active.aborts t p world := by
  unfold Pool.next_index.aborts
  cases Pool.active.aborts t p world <;> simp

theorem k64 : (BoundedNat.convert (64 : BoundedNat (2^64)) : BoundedNat (2^128)).val = 64 := by
  rw [c128]; rfl

theorem room_for_aborts_eq (p : Pool.Pool t) (r q : BoundedNat (2^64)) (world : World) :
    Pool.room_for.aborts t p (BoundedNat.convert r) (BoundedNat.convert q) true world
      = Pool.active.aborts t p world := by
  unfold Pool.room_for.aborts
  cases h : Pool.active.aborts t p world with
  | Aborted c => rfl
  | NoAbort =>
    simp only [_root_.essey_v4_pool.Merkle_tree.next_index.aborts, two_mul_no_abort, sum1_no_abort,
      sum2_no_abort, sum3_no_abort _ _ _ _ k64, if_true, Bool.false_eq_true, if_false]

theorem room_for_fst (p : Pool.Pool t) (r q : BoundedNat (2^64)) (world : World) :
    (Pool.room_for t p (BoundedNat.convert r) (BoundedNat.convert q) true world).1
      = decide (¬ InReserve (Pool.next_index t p world).1.val r.val q.val) := by
  have hcap : (BoundedNat.convert Pool.large_uint_u64_1048576 : BoundedNat (2^128)).val = 1048576 := by
    rw [c128, Pool.large_uint_u64_1048576_val]
  unfold Pool.room_for Pool.next_index InReserve
  simp only [bn_le_decide, if_true, sum3_val _ _ _ _ k64, hcap]
  apply decide_eq_decide.mpr
  omega

/-- `pool::assert_new_business_room` returns exactly when the pool's tree can be read and the call is outside the
reserve that `unpriced::in_reserve` tests. -/
theorem new_business_room_returns_iff (p : Pool.Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    Pool.assert_new_business_room.aborts t p pairs world = .NoAbort ↔
      (Pool.next_index.aborts t p world = .NoAbort ∧ (Unpriced.in_reserve t p pairs world).1 = false) := by
  have hf := room_for_fst t p p.reserved_pairs pairs world
  unfold Pool.assert_new_business_room.aborts
  simp only [room_for_aborts_eq, next_index_aborts_eq, in_reserve_fst]
  rcases hrf : Pool.room_for t p (BoundedNat.convert p.reserved_pairs) (BoundedNat.convert pairs) true world
    with ⟨b, w1⟩
  rw [hrf] at hf
  simp only at hf
  subst hf
  cases h : Pool.active.aborts t p world with
  | Aborted c => simp
  | NoAbort =>
    by_cases hr : InReserve (Pool.next_index t p world).1.val p.reserved_pairs.val pairs.val <;> simp [hr]

/-- A5 (b): where the pool's tree can be read, `in_reserve` is true exactly when
`pool::assert_new_business_room` would refuse the same pairs. -/
theorem in_reserve_iff_room_refused (p : Pool.Pool t) (pairs : BoundedNat (2^64)) (world : World)
    (h : Pool.next_index.aborts t p world = .NoAbort) :
    (Unpriced.in_reserve t p pairs world).1 = true ↔
      Pool.assert_new_business_room.aborts t p pairs world ≠ .NoAbort := by
  rw [Ne, new_business_room_returns_iff]
  cases (Unpriced.in_reserve t p pairs world).1 <;> simp [h]

/-- `unpriced::assert_open` returns exactly when the feed is down or the pool is in its reserve. -/
theorem assert_open_returns_iff (feed_down : Bool) (p : Pool.Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    Unpriced.assert_open.aborts t feed_down p pairs world = .NoAbort ↔
      (feed_down = true ∨
        (Pool.next_index.aborts t p world = .NoAbort ∧ (Unpriced.in_reserve t p pairs world).1 = true)) := by
  unfold Unpriced.assert_open.aborts Unpriced.assert_open.aborts.cont_0
  simp only [in_reserve_aborts_eq]
  cases feed_down with
  | true => simp
  | false =>
    rcases hir : Unpriced.in_reserve t p pairs world with ⟨b, w1⟩
    cases h : Pool.next_index.aborts t p world with
    | Aborted c => simp
    | NoAbort => cases b <;> simp

theorem room_for_world (p : Pool.Pool t) (a b : BoundedNat (2^128)) (nb : Bool) (world : World) :
    (Pool.room_for t p a b nb world).2 = world := by
  unfold Pool.room_for
  exact active_world t p world

theorem new_business_room_world (p : Pool.Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    Pool.assert_new_business_room t p pairs world = world := by
  have h := room_for_world t p (BoundedNat.convert p.reserved_pairs) (BoundedNat.convert pairs) true world
  unfold Pool.assert_new_business_room
  rcases hrf : Pool.room_for t p (BoundedNat.convert p.reserved_pairs) (BoundedNat.convert pairs) true world
    with ⟨b, w1⟩
  rw [hrf] at h
  simp only at h
  subst h
  simp only [hrf]
  cases b <;> simp

theorem assert_open_world (feed_down : Bool) (p : Pool.Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    Unpriced.assert_open t feed_down p pairs world = world := by
  have h := in_reserve_world t p pairs world
  unfold Unpriced.assert_open
  cases feed_down with
  | true => rfl
  | false =>
    rcases hir : Unpriced.in_reserve t p pairs world with ⟨b, w1⟩
    rw [hir] at h
    simp only at h
    subst h
    cases b <;> rfl

end reserve

open essey_v3_oracle_pyth in
/-- `unpriced::pyth_down` returns only on a market bound to one of the two Pyth witnesses and to this object. -/
theorem pyth_down_returns_only_if (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1] (m : Market.Market t0 t1)
    (obj : _root_.PythProCompatible.Price_info.PriceInfoObject) (clock : _root_.Clock.Clock)
    (h : Unpriced.pyth_down.aborts t0 t1 m obj clock = .NoAbort) :
    (m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) Pyth_oracle.PythOracleInverse ∨
      m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) Pyth_oracle.PythOracle) ∧
    m.feed_id = _root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj := by
  unfold Unpriced.pyth_down.aborts at h
  simp only [Market.oracle_of.aborts, Market.oracle_of] at h
  by_cases h3 : m.feed_id = _root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj
  · by_cases h1 : m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) Pyth_oracle.PythOracleInverse
    · exact ⟨Or.inl h1, h3⟩
    · by_cases h2 : m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) Pyth_oracle.PythOracle
      · exact ⟨Or.inr h2, h3⟩
      · simp [h1, h2] at h
  · simp [h3] at h

end Proofs.DoorFacts
