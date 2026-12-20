import essey_v4_price_specs.Reading
import essey_v4_price_specs.Windows
import essey_v4_price_specs.Door

/-! `price::new` in plain numbers: `Accepts` is its acceptance rule over the argument values, and the function
returns exactly when `Accepts` holds. The reader and unpriced-door proofs all go through these facts. -/
namespace Proofs.PriceFacts

open essey_v3_market.Price

/-- Both prices positive, a negative exponent of magnitude at most 18, both publish times within 300 s of `now`,
each confidence at most 1% of its price (`conf * 10000 ≤ price * 100`). -/
def Accepts (sn : Bool) (s sc sp : Nat) (en : Bool) (e ec ep : Nat) (xn : Bool) (x now : Nat) : Prop :=
  sn = false ∧ 0 < s ∧ en = false ∧ 0 < e ∧ xn = true ∧ x ≤ 18 ∧
  (now ≤ sp + 300 ∧ sp ≤ now + 300) ∧ (now ≤ ep + 300 ∧ ep ≤ now + 300) ∧ sc * 100 ≤ s ∧ ec * 100 ≤ e

theorem c128 (a : BoundedNat (2^64)) : (BoundedNat.convert a : BoundedNat (2^128)).val = a.val :=
  BoundedNat.convert_val_of_bound_le a (by decide)

theorem mul128 {n : Nat} (a b : BoundedNat n) (h : a.val * b.val < n) :
    (BoundedNat.mul a b).val = a.val * b.val :=
  BoundedNat.mul_val_of_no_overflow a b h

theorem add128 {n : Nat} (a b : BoundedNat n) (h : a.val + b.val < n) :
    (BoundedNat.add a b).val = a.val + b.val :=
  BoundedNat.add_val_of_no_overflow a b h

theorem narrow_eq (p c : BoundedNat (2^64)) : narrow p c = decide (c.val * 100 ≤ p.val) := by
  have hp := p.property
  have hc := c.property
  have h1 : (BoundedNat.mul (BoundedNat.convert c : BoundedNat (2^128))
      (BoundedNat.convert large_uint_u64_10000 : BoundedNat (2^128))).val = c.val * 10000 := by
    rw [mul128 _ _ (by rw [c128, c128, large_uint_u64_10000_val]; omega), c128, c128, large_uint_u64_10000_val]
  have h100 : (100 : BoundedNat (2^64)).val = 100 := rfl
  have h2 : (BoundedNat.mul (BoundedNat.convert p : BoundedNat (2^128))
      (BoundedNat.convert (100 : BoundedNat (2^64)) : BoundedNat (2^128))).val = p.val * 100 := by
    rw [mul128 _ _ (by rw [c128, c128, h100]; omega), c128, c128, h100]
  unfold narrow
  simp only [bn_le_decide, h1, h2]
  apply decide_eq_decide.mpr
  omega

theorem narrow_no_abort (p c : BoundedNat (2^64)) : narrow.aborts p c = .NoAbort := by
  have hp := p.property
  have hc := c.property
  have h100 : (100 : BoundedNat (2^64)).val = 100 := rfl
  unfold narrow.aborts
  simp only [BoundedNat.mul_aborts_eq_false_of_lt _ _
      (show (BoundedNat.convert c : BoundedNat (2^128)).val *
        (BoundedNat.convert large_uint_u64_10000 : BoundedNat (2^128)).val < 2^128 by
          rw [c128, c128, large_uint_u64_10000_val]; omega),
    BoundedNat.mul_aborts_eq_false_of_lt _ _
      (show (BoundedNat.convert p : BoundedNat (2^128)).val *
        (BoundedNat.convert (100 : BoundedNat (2^64)) : BoundedNat (2^128)).val < 2^128 by
          rw [c128, c128, h100]; omega),
    Bool.false_eq_true, if_false]

theorem diff_no_abort (a b : BoundedNat (2^64)) : _root_.U64.diff.aborts a b = .NoAbort := by
  unfold _root_.U64.diff.aborts _root_.U64.diff.aborts.cont_0
  simp only [bn_gt_decide_lt]
  by_cases h : b.val < a.val
  · have h' : ¬ a.val < b.val := by omega
    simp [h, h']
  · have h' : ¬ b.val < a.val := h
    simp [h]

theorem diff_le_300 (a b : BoundedNat (2^64)) :
    BoundedNat.le (_root_.U64.diff a b) (300 : BoundedNat (2^64))
      = decide (a.val ≤ b.val + 300 ∧ b.val ≤ a.val + 300) := by
  have h300 : (300 : BoundedNat (2^64)).val = 300 := rfl
  unfold _root_.U64.diff
  simp only [bn_gt_decide_lt, bn_le_decide, h300]
  by_cases h : b.val < a.val
  · simp only [h, decide_true, if_true]
    apply decide_eq_decide.mpr
    show a.val - b.val ≤ 300 ↔ _
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    apply decide_eq_decide.mpr
    show b.val - a.val ≤ 300 ↔ _
    omega


/-- `price::new` returns exactly when `Accepts` holds of its arguments and the clock in whole seconds. -/
theorem new_returns_iff (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] (w : t)
    (fid : _root_.Object.ID) (sn : Bool) (s sc sp : BoundedNat (2^64)) (en : Bool) (e ec ep : BoundedNat (2^64))
    (xn : Bool) (x : BoundedNat (2^64)) (clock : _root_.Clock.Clock) :
    new.aborts t w fid sn s sc sp en e ec ep xn x clock = .NoAbort ↔
      Accepts sn s.val sc.val sp.val en e.val ec.val ep.val xn x.val ((_root_.Clock.timestamp_ms clock).val / 1000) := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  have h1000 : (1000 : BoundedNat (2^64)).val = 1000 := rfl
  have hdiv : ∀ a : BoundedNat (2^64), BoundedNat.div_aborts a (1000 : BoundedNat (2^64)) = false := fun _ => rfl
  have hnow : (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64))).val
      = (_root_.Clock.timestamp_ms clock).val / 1000 := rfl
  have hcv : BoundedNat.convert_aborts (bound_to := 2^8) x = decide (x.val ≥ 2^8) := bn_convert_aborts_decide x
  unfold Accepts new.aborts new.aborts.cont_0.cont_0.cont_0 new.aborts.cont_0.cont_0.cont_0.cont_0.cont_0
  simp only [_root_.Clock.timestamp_ms.aborts, hdiv, diff_no_abort, narrow_no_abort, narrow_eq, diff_le_300,
    _root_.U64.min.aborts, hcv]
  simp only [bn_gt_decide_lt, bn_le_decide, h0, h18, hnow]
  cases sn <;> cases en <;> cases xn <;> simp
  all_goals (repeat' split)
  all_goals first
    | omega
    | (simp_all; done)
    | (simp_all; omega)

/-- The `Reading` that `price::new` returns carries its arguments: the witness type, the feed id, both prices, the
exponent magnitude and the older publish time. -/
theorem new_value (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] (w : t)
    (fid : _root_.Object.ID) (sn : Bool) (s sc sp : BoundedNat (2^64)) (en : Bool) (e ec ep : BoundedNat (2^64))
    (xn : Bool) (x : BoundedNat (2^64)) (clock : _root_.Clock.Clock)
    (h : new.aborts t w fid sn s sc sp en e ec ep xn x clock = .NoAbort) :
    new t w fid sn s sc sp en e ec ep xn x clock =
      { oracle := _root_.Type_name.with_original_ids (U := _root_.TyCode) t, feed_id := fid, spot := s, ema := e,
        expo := (BoundedNat.convert x : BoundedNat (2^8)), publish_s := _root_.U64.min sp ep } := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  have hnow : (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64))).val
      = (_root_.Clock.timestamp_ms clock).val / 1000 := rfl
  obtain ⟨hsn, hs, hen, he, hxn, hx, hfs, hfe, hcs, hce⟩ := (new_returns_iff t w fid sn s sc sp en e ec ep xn x clock).mp h
  subst hsn hen hxn
  unfold new
  simp only [narrow_eq, diff_le_300]
  simp only [bn_gt_decide_lt, bn_le_decide, h0, h18, hnow]
  simp [hs, he, hx, hfs, hfe, hcs, hce]

theorem result_aborted_iff (r : _root_.Abort.AbortResult _root_.Abort.AbortCode) :
    ((match r with
      | .NoAbort => false
      | .Aborted _ => true) = true) ↔ r ≠ .NoAbort := by
  cases r <;> simp

theorem add300 (a : BoundedNat (2^64)) :
    (BoundedNat.add (BoundedNat.convert a : BoundedNat (2^128)) (300 : BoundedNat (2^128))).val = a.val + 300 := by
  have ha := a.property
  have h300 : (300 : BoundedNat (2^128)).val = 300 := rfl
  rw [add128 _ _ (by rw [c128, h300]; omega), c128, h300]

theorem mul100 (a : BoundedNat (2^64)) :
    (BoundedNat.mul (BoundedNat.convert a : BoundedNat (2^128)) (100 : BoundedNat (2^128))).val = a.val * 100 := by
  have ha := a.property
  have h100 : (100 : BoundedNat (2^128)).val = 100 := rfl
  rw [mul128 _ _ (by rw [c128, h100]; omega), c128, h100]

open essey_v4_price_specs.Reading in
/-- The spec helper `reading::accepted` is `Accepts` of the same values. -/
theorem accepted_iff (sn : Bool) (s sc sp : BoundedNat (2^64)) (en : Bool) (e ec ep : BoundedNat (2^64))
    (xn : Bool) (x now : BoundedNat (2^64)) :
    accepted sn s sc sp en e ec ep xn x now = true ↔
      Accepts sn s.val sc.val sp.val en e.val ec.val ep.val xn x.val now.val := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  unfold Accepts accepted within_300
  simp only [bn_gt_decide_lt, bn_le_decide, h0, h18, add300, mul100, c128]
  cases sn <;> cases en <;> cases xn <;> simp
  all_goals (repeat' split)
  all_goals first
    | omega
    | (simp_all; done)
    | (simp_all; omega)

open essey_v3_oracle_local in
/-- `Accepts` of the fields a stand-in object stores. -/
def StandinAccepts (obj : Standin.PriceInfoObject) (now : Nat) : Prop :=
  Accepts obj.price_info.price_feed.price.price.negative obj.price_info.price_feed.price.price.magnitude.val
    obj.price_info.price_feed.price.conf.val obj.price_info.price_feed.price.timestamp.val
    obj.price_info.price_feed.ema_price.price.negative obj.price_info.price_feed.ema_price.price.magnitude.val
    obj.price_info.price_feed.ema_price.conf.val obj.price_info.price_feed.ema_price.timestamp.val
    obj.price_info.price_feed.price.expo.negative obj.price_info.price_feed.price.expo.magnitude.val now

open essey_v3_oracle_local in
/-- The stand-in reader returns exactly when the stored feed is accepted at the clock. -/
theorem standin_read_returns_iff (obj : Standin.PriceInfoObject) (clock : _root_.Clock.Clock) :
    Standin_oracle.read.aborts obj clock = .NoAbort ↔
      StandinAccepts obj ((_root_.Clock.timestamp_ms clock).val / 1000) := by
  unfold Standin_oracle.read.aborts StandinAccepts
  simp only [Standin.price_info.aborts, Standin.spot.aborts, Standin.ema.aborts, Standin.is_negative.aborts,
    Standin.magnitude.aborts, Standin.conf.aborts, Standin.timestamp.aborts, Standin.expo_negative.aborts,
    Standin.expo_magnitude.aborts]
  exact new_returns_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _

open essey_v3_oracle_local in
/-- What the stand-in reader returns is what the object stores. -/
theorem standin_read_value (obj : Standin.PriceInfoObject) (clock : _root_.Clock.Clock)
    (h : Standin_oracle.read.aborts obj clock = .NoAbort) :
    Standin_oracle.read obj clock =
      { oracle := _root_.Type_name.with_original_ids (U := _root_.TyCode) Standin_oracle.StandinOracle,
        feed_id := _root_.Object.id Standin.PriceInfoObject obj,
        spot := obj.price_info.price_feed.price.price.magnitude,
        ema := obj.price_info.price_feed.ema_price.price.magnitude,
        expo := (BoundedNat.convert obj.price_info.price_feed.price.expo.magnitude : BoundedNat (2^8)),
        publish_s := _root_.U64.min obj.price_info.price_feed.price.timestamp
          obj.price_info.price_feed.ema_price.timestamp } := by
  unfold Standin_oracle.read.aborts at h
  simp only [Standin.price_info.aborts, Standin.spot.aborts, Standin.ema.aborts, Standin.is_negative.aborts,
    Standin.magnitude.aborts, Standin.conf.aborts, Standin.timestamp.aborts, Standin.expo_negative.aborts,
    Standin.expo_magnitude.aborts] at h
  unfold Standin_oracle.read
  exact new_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

theorem aborts_iff_of {r : _root_.Abort.AbortResult _root_.Abort.AbortCode} {b : Bool} :
    (r = .NoAbort ↔ b = true) →
    (((match r with
      | .NoAbort => false
      | .Aborted _ => true) = true) ↔ ¬ (b = true)) := by
  intro h
  cases r with
  | NoAbort => simpa using h.mp rfl
  | Aborted c =>
    cases b with
    | false => simp
    | true => exact absurd (h.mpr rfl) (by simp)

theorem expo_roundtrip (x : BoundedNat (2^64)) (h : x.val ≤ 18) :
    (BoundedNat.convert (BoundedNat.convert x : BoundedNat (2^8)) : BoundedNat (2^64)) = x := by
  apply BoundedNat.ext
  rw [BoundedNat.convert_val_of_bound_le _ (by decide), BoundedNat.convert_val_of_lt _ (by omega)]

/-- The OPEN window: at most 0.5% under the live price, and not above it. -/
def InDown (live p : Nat) : Prop := live * 9950 / 10000 ≤ p ∧ p ≤ live

/-- The LIQUIDATE window: at most 0.5% over the live price, and not below it. -/
def InUp (live p : Nat) : Prop := live ≤ p ∧ p ≤ live * 10050 / 10000

instance (live p : Nat) : Decidable (InDown live p) := by unfold InDown; exact inferInstance

instance (live p : Nat) : Decidable (InUp live p) := by unfold InUp; exact inferInstance

theorem divv {b : Nat} (x y : BoundedNat b) : (BoundedNat.div x y).val = x.val / y.val := rfl

theorem min_val (a b : BoundedNat (2^64)) : (_root_.U64.min a b).val = min a.val b.val := by
  unfold _root_.U64.min
  simp only [bn_lt_decide]
  by_cases h : a.val < b.val
  · simp only [h, decide_true, if_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega

open essey_v3_market in
theorem market_up_factor :
    (BoundedNat.convert (BoundedNat.add Market.large_uint_u64_10000 (50 : BoundedNat (2^64))) : BoundedNat (2^128)).val
      = 10050 := by
  have h50 : (50 : BoundedNat (2^64)).val = 50 := rfl
  rw [c128, add128 _ _ (by rw [Market.large_uint_u64_10000_val, h50]; decide),
    Market.large_uint_u64_10000_val, h50]

open essey_v3_market in
theorem market_down_factor :
    (BoundedNat.convert (BoundedNat.sub Market.large_uint_u64_10000 (50 : BoundedNat (2^64))) : BoundedNat (2^128)).val
      = 9950 := by
  have h50 : (50 : BoundedNat (2^64)).val = 50 := rfl
  rw [c128]
  show Market.large_uint_u64_10000.val - (50 : BoundedNat (2^64)).val = 9950
  rw [Market.large_uint_u64_10000_val, h50]

open essey_v3_market in
theorem market_bps : (BoundedNat.convert Market.large_uint_u64_10000 : BoundedNat (2^128)).val = 10000 := by
  rw [c128, Market.large_uint_u64_10000_val]

open essey_v3_market in
/-- `market::in_up_window` is the LIQUIDATE window of the two values. -/
theorem market_in_up_window_eq (live claimed : BoundedNat (2^64)) :
    Market.in_up_window live claimed = decide (InUp live.val claimed.val) := by
  have hl := live.property
  have hm : (BoundedNat.mul (BoundedNat.convert live : BoundedNat (2^128))
      (BoundedNat.convert (BoundedNat.add Market.large_uint_u64_10000 (50 : BoundedNat (2^64))))).val
      = live.val * 10050 := by
    rw [mul128 _ _ (by rw [c128, market_up_factor]; omega), c128, market_up_factor]
  unfold Market.in_up_window InUp
  simp only [bn_lt_decide, bn_le_decide, divv, hm, c128, Market.large_uint_u64_10000_val]
  by_cases h : claimed.val < live.val
  · simp only [h, decide_true, if_true]
    symm
    apply decide_eq_false
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    apply decide_eq_decide.mpr
    omega

open essey_v3_market in
theorem market_in_up_window_no_abort (live claimed : BoundedNat (2^64)) :
    Market.in_up_window.aborts live claimed = .NoAbort := by
  have hl := live.property
  have h50 : (50 : BoundedNat (2^64)).val = 50 := rfl
  have ha : BoundedNat.add_aborts Market.large_uint_u64_10000 (50 : BoundedNat (2^64)) = false :=
    (bn_add_aborts_eq_false_iff _ _).mpr (by rw [Market.large_uint_u64_10000_val, h50]; decide)
  have hm : BoundedNat.mul_aborts (BoundedNat.convert live : BoundedNat (2^128))
      (BoundedNat.convert (BoundedNat.add Market.large_uint_u64_10000 (50 : BoundedNat (2^64)))) = false :=
    BoundedNat.mul_aborts_eq_false_of_lt _ _ (by rw [c128, market_up_factor]; omega)
  have hd : ∀ a : BoundedNat (2^128), BoundedNat.div_aborts a
      (BoundedNat.convert Market.large_uint_u64_10000 : BoundedNat (2^128)) = false := by
    intro a
    exact (bn_div_aborts_eq_false_iff _ _).mpr (by rw [market_bps]; decide)
  unfold Market.in_up_window.aborts
  simp only [ha, hm, hd, Bool.false_eq_true, if_false]
  split <;> rfl

open essey_v3_market in
/-- `market::liquidate_price_ok`: each claim is inside the LIQUIDATE window of its own live price. -/
theorem liquidate_price_ok_eq (r : Price.Reading) (ps pe : BoundedNat (2^64)) :
    Market.liquidate_price_ok r ps pe = decide (InUp r.spot.val ps.val ∧ InUp r.ema.val pe.val) := by
  unfold Market.liquidate_price_ok
  simp only [market_in_up_window_eq, Price.spot, Price.ema]
  by_cases h : InUp r.spot.val ps.val <;> simp [h]

open essey_v3_market in
theorem liquidate_price_ok_no_abort (r : Price.Reading) (ps pe : BoundedNat (2^64)) :
    Market.liquidate_price_ok.aborts r ps pe = .NoAbort := by
  unfold Market.liquidate_price_ok.aborts Market.liquidate_price_ok.aborts.cont_0
  simp only [Price.spot.aborts, Price.ema.aborts, market_in_up_window_no_abort]
  split <;> rfl

open essey_v3_market in
theorem open_floor_val (live : BoundedNat (2^64)) :
    (BoundedNat.div (BoundedNat.mul (BoundedNat.convert live : BoundedNat (2^128))
      (BoundedNat.convert (BoundedNat.sub Market.large_uint_u64_10000 (50 : BoundedNat (2^64)))))
      (BoundedNat.convert Market.large_uint_u64_10000 : BoundedNat (2^128))).val = live.val * 9950 / 10000 := by
  have hl := live.property
  rw [divv, mul128 _ _ (by rw [c128, market_down_factor]; omega), c128, market_down_factor, market_bps]

open essey_v3_market in
/-- `market::open_price_ok`: one price, inside the OPEN window of `min(spot, ema)`. -/
theorem open_price_ok_eq (r : Price.Reading) (ps pe : BoundedNat (2^64)) :
    Market.open_price_ok r ps pe = decide (ps.val = pe.val ∧ InDown (min r.spot.val r.ema.val) ps.val) := by
  have hlive := (_root_.U64.min r.spot r.ema).property
  have hf := open_floor_val (_root_.U64.min r.spot r.ema)
  have hc : (BoundedNat.convert (BoundedNat.div (BoundedNat.mul
      (BoundedNat.convert (_root_.U64.min r.spot r.ema) : BoundedNat (2^128))
      (BoundedNat.convert (BoundedNat.sub Market.large_uint_u64_10000 (50 : BoundedNat (2^64)))))
      (BoundedNat.convert Market.large_uint_u64_10000 : BoundedNat (2^128))) : BoundedNat (2^64)).val
      = (_root_.U64.min r.spot r.ema).val * 9950 / 10000 := by
    rw [BoundedNat.convert_val_of_lt _ (by rw [hf]; omega), hf]
  unfold Market.open_price_ok InDown
  simp only [bn_neq_decide, bn_ge_decide_le, bn_le_decide, Price.spot, Price.ema, hc, min_val]
  by_cases h : ps.val = pe.val
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, true_and]
    by_cases h2 : min r.spot.val r.ema.val * 9950 / 10000 ≤ pe.val <;> simp [h2]
  · simp [h]

open essey_v3_market in
theorem open_price_ok_no_abort (r : Price.Reading) (ps pe : BoundedNat (2^64)) :
    Market.open_price_ok.aborts r ps pe = .NoAbort := by
  have hlive := (_root_.U64.min r.spot r.ema).property
  have hf := open_floor_val (_root_.U64.min r.spot r.ema)
  have h50 : (50 : BoundedNat (2^64)).val = 50 := rfl
  have hs : BoundedNat.sub_aborts Market.large_uint_u64_10000 (50 : BoundedNat (2^64)) = false :=
    (bn_sub_aborts_eq_false_iff_le _ _).mpr (by rw [Market.large_uint_u64_10000_val, h50]; decide)
  have hm : BoundedNat.mul_aborts (BoundedNat.convert (_root_.U64.min r.spot r.ema) : BoundedNat (2^128))
      (BoundedNat.convert (BoundedNat.sub Market.large_uint_u64_10000 (50 : BoundedNat (2^64)))) = false :=
    BoundedNat.mul_aborts_eq_false_of_lt _ _ (by rw [c128, market_down_factor]; omega)
  have hd : ∀ a : BoundedNat (2^128), BoundedNat.div_aborts a
      (BoundedNat.convert Market.large_uint_u64_10000 : BoundedNat (2^128)) = false := by
    intro a
    exact (bn_div_aborts_eq_false_iff _ _).mpr (by rw [market_bps]; decide)
  have hc : BoundedNat.convert_aborts (bound_to := 2^64) (BoundedNat.div (BoundedNat.mul
      (BoundedNat.convert (_root_.U64.min r.spot r.ema) : BoundedNat (2^128))
      (BoundedNat.convert (BoundedNat.sub Market.large_uint_u64_10000 (50 : BoundedNat (2^64)))))
      (BoundedNat.convert Market.large_uint_u64_10000 : BoundedNat (2^128))) = false :=
    (bn_convert_aborts_eq_false_iff _).mpr (by rw [hf]; omega)
  unfold Market.open_price_ok.aborts Market.open_price_ok.aborts.cont_0
  simp only [Price.spot.aborts, Price.ema.aborts, _root_.U64.min.aborts, Price.spot, Price.ema, hs, hm, hd, hc,
    Bool.false_eq_true, if_false]
  split <;> rfl

open essey_v4_price_specs in
theorem spec_in_down_window_eq (live p : BoundedNat (2^64)) :
    Windows.in_down_window live p = decide (InDown live.val p.val) := by
  have hl := live.property
  have hm : (BoundedNat.mul (BoundedNat.convert live : BoundedNat (2^128)) Windows.large_uint_u128_9950).val
      = live.val * 9950 := by
    rw [mul128 _ _ (by rw [c128, Windows.large_uint_u128_9950_val]; omega), c128, Windows.large_uint_u128_9950_val]
  unfold Windows.in_down_window InDown
  simp only [bn_le_decide, divv, hm, Windows.large_uint_u128_10000_val, c128]
  by_cases h : live.val * 9950 / 10000 ≤ p.val <;> simp [h]

open essey_v4_price_specs in
theorem spec_in_up_window_eq (live p : BoundedNat (2^64)) :
    Windows.in_up_window live p = decide (InUp live.val p.val) := by
  have hl := live.property
  have hm : (BoundedNat.mul (BoundedNat.convert live : BoundedNat (2^128)) Windows.large_uint_u128_10050).val
      = live.val * 10050 := by
    rw [mul128 _ _ (by rw [c128, Windows.large_uint_u128_10050_val]; omega), c128,
      Windows.large_uint_u128_10050_val]
  unfold Windows.in_up_window InUp
  simp only [bn_le_decide, divv, hm, Windows.large_uint_u128_10000_val, c128]
  by_cases h : live.val ≤ p.val <;> simp [h]

open essey_v3_market in
/-- `market::assert_reading` returns exactly for a reading of the market's own oracle type and feed. -/
theorem assert_reading_returns_iff (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1] (m : Market.Market t0 t1)
    (r : Price.Reading) :
    Market.assert_reading.aborts t0 t1 m r = .NoAbort ↔ (r.oracle = m.oracle ∧ r.feed_id = m.feed_id) := by
  unfold Market.assert_reading.aborts Market.assert_reading.aborts.cont_0
  simp only [Price.oracle.aborts, Price.feed_id.aborts, Price.oracle, Price.feed_id]
  by_cases h1 : r.oracle = m.oracle <;> by_cases h2 : r.feed_id = m.feed_id <;> simp [h1, h2]

open essey_v3_market essey_v4 in
/-- A3: `action::priced_dir` returns only for a reading the market accepts and three prices inside its windows:
`prices[0]` in the OPEN window of `min(spot, ema)`, `prices[1]` and `prices[2]` in the LIQUIDATE windows of spot
and EMA. -/
theorem priced_dir_returns_only_if (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
    (pool_l : _root_.essey_v4_pool.Pool.Pool t1) (pool_c : _root_.essey_v4_pool.Pool.Pool t0)
    (m : Market.Market t0 t1) (r : Price.Reading) (cfg_l : _root_.essey_v3_config.Fee_config.FeeConfig t1)
    (cfg_c : _root_.essey_v3_config.Fee_config.FeeConfig t0) (prices : List (BoundedNat (2^64)))
    (h : Action.priced_dir.aborts t0 t1 pool_l pool_c m r cfg_l cfg_c prices = .NoAbort) :
    (r.oracle = m.oracle ∧ r.feed_id = m.feed_id) ∧
    (_root_.MoveVector.length (BoundedNat (2^64)) prices).val = 3 ∧
    InDown (min r.spot.val r.ema.val) (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 0).val ∧
    InUp r.spot.val (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 1).val ∧
    InUp r.ema.val (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 2).val := by
  have h3 : (3 : BoundedNat (2^64)).val = 3 := rfl
  unfold Action.priced_dir.aborts at h
  cases ha : Market.assert_reading.aborts t0 t1 m r with
  | Aborted c => rw [ha] at h; cases h
  | NoAbort =>
    rw [ha] at h
    simp only [bn_eq_decide, h3] at h
    by_cases hl : (_root_.MoveVector.length (BoundedNat (2^64)) prices).val = 3
    · simp only [hl, decide_true, if_true] at h
      unfold Action.priced_dir.aborts.cont_0 Action.priced_dir.aborts.cont_0.cont_0 at h
      simp only [open_price_ok_no_abort, liquidate_price_ok_no_abort, open_price_ok_eq, liquidate_price_ok_eq] at h
      refine ⟨(assert_reading_returns_iff t0 t1 m r).mp ha, hl, ?_⟩
      by_cases hd : InDown (min r.spot.val r.ema.val) (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 0).val
      · by_cases hu : InUp r.spot.val (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 1).val ∧
            InUp r.ema.val (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 2).val
        · exact ⟨hd, hu.1, hu.2⟩
        · exfalso
          simp only [hd, hu, and_self, decide_true, decide_false, if_true, Bool.false_eq_true, if_false] at h
          repeat' split at h
          all_goals cases h
      · exfalso
        simp only [hd, and_false, decide_false, Bool.false_eq_true, if_false] at h
        repeat' split at h
        all_goals cases h
    · simp only [hl, decide_false, Bool.false_eq_true, if_false] at h
      cases h

end Proofs.PriceFacts
