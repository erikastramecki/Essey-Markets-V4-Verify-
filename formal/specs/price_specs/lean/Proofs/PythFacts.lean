import Proofs.DoorFacts

/-! The forward Pyth reader `pyth_oracle::read` and its mirror in `unpriced.move`. The inverse reader is in
`Proofs.InverseFacts`. -/
namespace Proofs.PythFacts

open Proofs.PriceFacts Proofs.DoorFacts

theorem p_magnitude_no_abort (i : PythProCompatible.I64.I64) :
    essey_v3_oracle_pyth.Pyth_oracle.magnitude.aborts i = .NoAbort := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.magnitude.aborts essey_v3_oracle_pyth.Pyth_oracle.magnitude.aborts.cont_0
  simp only [PythProCompatible.I64.get_is_negative.aborts, PythProCompatible.I64.get_is_negative,
    PythProCompatible.I64.get_magnitude_if_negative.aborts, PythProCompatible.I64.get_magnitude_if_positive.aborts]
  cases i.negative <;> simp

theorem u_magnitude_no_abort (i : PythProCompatible.I64.I64) :
    essey_v4.Unpriced.magnitude.aborts i = .NoAbort := by
  unfold essey_v4.Unpriced.magnitude.aborts essey_v4.Unpriced.magnitude.aborts.cont_0
  simp only [PythProCompatible.I64.get_is_negative.aborts, PythProCompatible.I64.get_is_negative,
    PythProCompatible.I64.get_magnitude_if_negative.aborts, PythProCompatible.I64.get_magnitude_if_positive.aborts]
  cases i.negative <;> simp

theorem p_magnitude_eq (i : PythProCompatible.I64.I64) :
    essey_v3_oracle_pyth.Pyth_oracle.magnitude i = i.magnitude := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.magnitude
  simp only [PythProCompatible.I64.get_is_negative, PythProCompatible.I64.get_magnitude_if_negative,
    PythProCompatible.I64.get_magnitude_if_positive]
  cases i.negative <;> simp

theorem u_magnitude_eq (i : PythProCompatible.I64.I64) : essey_v4.Unpriced.magnitude i = i.magnitude := by
  unfold essey_v4.Unpriced.magnitude
  simp only [PythProCompatible.I64.get_is_negative, PythProCompatible.I64.get_magnitude_if_negative,
    PythProCompatible.I64.get_magnitude_if_positive]
  cases i.negative <;> simp

theorem p_rejected_forward_no_abort (px expo : PythProCompatible.I64.I64) :
    essey_v3_oracle_pyth.Pyth_oracle.rejected_forward.aborts px expo = .NoAbort := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.rejected_forward.aborts
    essey_v3_oracle_pyth.Pyth_oracle.rejected_forward.aborts.cont_0
  simp only [PythProCompatible.I64.get_is_negative.aborts, p_magnitude_no_abort]
  repeat' split
  all_goals rfl

theorem u_rejected_forward_no_abort (px expo : PythProCompatible.I64.I64) :
    essey_v4.Unpriced.rejected_forward.aborts px expo = .NoAbort := by
  unfold essey_v4.Unpriced.rejected_forward.aborts essey_v4.Unpriced.rejected_forward.aborts.cont_0
  simp only [PythProCompatible.I64.get_is_negative.aborts, u_magnitude_no_abort]
  repeat' split
  all_goals rfl

/-- `price::new` aborts whenever the exponent is not negative. -/
theorem new_aborts_of_expo_sign (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] (w : t)
    (fid : _root_.Object.ID) (sn : Bool) (s sc sp : BoundedNat (2^64)) (en : Bool) (e ec ep : BoundedNat (2^64))
    (x : BoundedNat (2^64)) (clock : _root_.Clock.Clock) :
    essey_v3_market.Price.new.aborts t w fid sn s sc sp en e ec ep false x clock ≠ .NoAbort := by
  intro h
  have := (new_returns_iff t w fid sn s sc sp en e ec ep false x clock).mp h
  exact absurd this.2.2.2.2.1 (by simp)

/-- What `from_prices` passes to `price::new` when both exponents are negative: the spot fields as stored, the EMA
magnitude and confidence rewritten into the spot exponent by `align_to_expo`, the EMA's own sign and publish time. -/
def ForwardArgs (spot ema : PythProCompatible.Price.Price) : BoundedNat (2^64) × BoundedNat (2^64) :=
  essey_v3_oracle_pyth.Pyth_oracle.align_to_expo ema.price.magnitude ema.conf ema.expo.magnitude
    spot.expo.magnitude

/-- `Accepts` of the fields a forward Pyth quote stores, with the EMA aligned to the spot exponent. -/
def ForwardAccepts (spot ema : PythProCompatible.Price.Price) (now : Nat) : Prop :=
  Accepts spot.price.negative spot.price.magnitude.val spot.conf.val spot.timestamp.val ema.price.negative
    (ForwardArgs spot ema).1.val (ForwardArgs spot ema).2.val ema.timestamp.val true spot.expo.magnitude.val now

/-- Where `from_prices` returns, both exponents are negative, the stored quote passes the acceptance rule at the
clock (spot and EMA publish times, both confidences, the spot exponent), and the result is `price::new` under the
`PythOracle` witness of exactly those stored fields. -/
theorem from_prices_concrete (fid : _root_.Object.ID) (spot ema : PythProCompatible.Price.Price)
    (clock : _root_.Clock.Clock)
    (h : essey_v3_oracle_pyth.Pyth_oracle.from_prices.aborts fid spot ema clock = .NoAbort) :
    spot.expo.negative = true ∧ ema.expo.negative = true ∧
    ForwardAccepts spot ema ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
    essey_v3_oracle_pyth.Pyth_oracle.from_prices fid spot ema clock =
      { oracle := _root_.Type_name.with_original_ids (U := _root_.TyCode)
          essey_v3_oracle_pyth.Pyth_oracle.PythOracle,
        feed_id := fid, spot := spot.price.magnitude, ema := (ForwardArgs spot ema).1,
        expo := (BoundedNat.convert spot.expo.magnitude : BoundedNat (2^8)),
        publish_s := _root_.U64.min spot.timestamp ema.timestamp } := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.from_prices.aborts
    essey_v3_oracle_pyth.Pyth_oracle.from_prices.aborts.cont_0
    essey_v3_oracle_pyth.Pyth_oracle.from_prices.aborts.cont_0.cont_0 at h
  unfold essey_v3_oracle_pyth.Pyth_oracle.from_prices ForwardAccepts ForwardArgs
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_conf.aborts, PythProCompatible.Price.get_timestamp.aborts,
    PythProCompatible.I64.get_is_negative.aborts, p_magnitude_no_abort, p_magnitude_eq,
    PythProCompatible.Price.get_expo, PythProCompatible.Price.get_price, PythProCompatible.Price.get_conf,
    PythProCompatible.Price.get_timestamp, PythProCompatible.I64.get_is_negative] at h ⊢
  cases hs : spot.expo.negative <;> cases he : ema.expo.negative <;>
    simp only [hs, he, if_true, if_false, Bool.false_eq_true] at h ⊢
  · exact absurd h (new_aborts_of_expo_sign _ _ _ _ _ _ _ _ _ _ _ _ _)
  · exact absurd h (new_aborts_of_expo_sign _ _ _ _ _ _ _ _ _ _ _ _ _)
  · cases h
  · split at h
    · exact ⟨trivial, trivial, (new_returns_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h,
        new_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩
    · cases h

/-- The two prices a Pyth object stores. -/
def stored_spot (obj : _root_.PythProCompatible.Price_info.PriceInfoObject) : PythProCompatible.Price.Price :=
  PythProCompatible.Price_feed.get_price (PythProCompatible.Price_info.get_price_feed
    (PythProCompatible.Price_info.get_price_info_from_price_info_object obj))

def stored_ema (obj : _root_.PythProCompatible.Price_info.PriceInfoObject) : PythProCompatible.Price.Price :=
  PythProCompatible.Price_feed.get_ema_price (PythProCompatible.Price_info.get_price_feed
    (PythProCompatible.Price_info.get_price_info_from_price_info_object obj))

/-- Where `pyth_oracle::read` returns, the object's stored quote passes the acceptance rule at the clock and the
reading is exactly those stored fields under the `PythOracle` witness and the object's id. -/
theorem read_concrete (obj : _root_.PythProCompatible.Price_info.PriceInfoObject) (clock : _root_.Clock.Clock)
    (h : essey_v3_oracle_pyth.Pyth_oracle.read.aborts obj clock = .NoAbort) :
    ForwardAccepts (stored_spot obj) (stored_ema obj) ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
    essey_v3_oracle_pyth.Pyth_oracle.read obj clock =
      { oracle := _root_.Type_name.with_original_ids (U := _root_.TyCode)
          essey_v3_oracle_pyth.Pyth_oracle.PythOracle,
        feed_id := _root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj,
        spot := (stored_spot obj).price.magnitude, ema := (ForwardArgs (stored_spot obj) (stored_ema obj)).1,
        expo := (BoundedNat.convert (stored_spot obj).expo.magnitude : BoundedNat (2^8)),
        publish_s := _root_.U64.min (stored_spot obj).timestamp (stored_ema obj).timestamp } := by
  unfold essey_v3_oracle_pyth.Pyth_oracle.read.aborts at h
  simp only [PythProCompatible.Price_info.get_price_info_from_price_info_object.aborts,
    PythProCompatible.Price_info.get_price_feed.aborts, PythProCompatible.Price_feed.get_price.aborts,
    PythProCompatible.Price_feed.get_ema_price.aborts] at h
  obtain ⟨_, _, hacc, hv⟩ := from_prices_concrete _ _ _ _ h
  exact ⟨hacc, hv⟩

/-- Where `pyth_oracle::read` returns, its reading carries the `PythOracle` witness type and the object's id. -/
theorem read_stamp (obj : _root_.PythProCompatible.Price_info.PriceInfoObject) (clock : _root_.Clock.Clock)
    (h : essey_v3_oracle_pyth.Pyth_oracle.read.aborts obj clock = .NoAbort) :
    (essey_v3_oracle_pyth.Pyth_oracle.read obj clock).oracle =
        _root_.Type_name.with_original_ids (U := _root_.TyCode) essey_v3_oracle_pyth.Pyth_oracle.PythOracle ∧
      (essey_v3_oracle_pyth.Pyth_oracle.read obj clock).feed_id =
        _root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj := by
  rw [(read_concrete obj clock h).2]
  exact ⟨rfl, rfl⟩

theorem le_cap_of_fits (X : BoundedNat (2^256))
    (h : ¬ BoundedNat.convert_aborts (bound_to := 2^64) X = true) :
    BoundedNat.le X essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615 = true := by
  have hcap := essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615_val
  have hx : X.val < 2^64 := by
    have := (bn_convert_aborts_eq_false_iff (bound_to := 2^64) X).mp (by simpa using h)
    exact this
  rw [bn_le_iff, hcap]
  omega

theorem cap_le_iff_not_gt (X : BoundedNat (2^256)) :
    BoundedNat.le X essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615
      = !(BoundedNat.gt X essey_v4.Unpriced.large_uint_u256_18446744073709551615) := by
  have hcapU := essey_v4.Unpriced.large_uint_u256_18446744073709551615_val
  have hcapP := essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615_val
  rw [bn_le_decide, bn_gt_decide_lt, hcapU, hcapP]
  by_cases hx : X.val ≤ 18446744073709551615
  · have : ¬ 18446744073709551615 < X.val := by omega
    simp [hx, this]
  · have : 18446744073709551615 < X.val := by omega
    simp [hx, this]

theorem fits_of_le_cap (X : BoundedNat (2^256))
    (h : BoundedNat.gt X essey_v4.Unpriced.large_uint_u256_18446744073709551615 = false) :
    BoundedNat.convert_aborts (bound_to := 2^64) X = false := by
  have hcapU := essey_v4.Unpriced.large_uint_u256_18446744073709551615_val
  have hx := (bn_gt_eq_false_iff_le _ _).mp h
  rw [hcapU] at hx
  exact (bn_convert_aborts_eq_false_iff X).mpr (by omega)

/-- The mirror `unpriced::align_to_expo` against `pyth_oracle::align_to_expo`: where the mirror's own arithmetic
does not abort, it reports `fits = true` exactly where the original returns, and then both give the same pair. -/
theorem align_mirror (m c f t : BoundedNat (2^64))
    (h : essey_v4.Unpriced.align_to_expo.aborts m c f t = .NoAbort) :
    (essey_v3_oracle_pyth.Pyth_oracle.align_to_expo.aborts m c f t = .NoAbort ↔
      (essey_v4.Unpriced.align_to_expo m c f t).1 = true) ∧
    ((essey_v4.Unpriced.align_to_expo m c f t).1 = true →
      essey_v3_oracle_pyth.Pyth_oracle.align_to_expo m c f t =
        ((essey_v4.Unpriced.align_to_expo m c f t).2.1, (essey_v4.Unpriced.align_to_expo m c f t).2.2)) := by
  have hcapU := essey_v4.Unpriced.large_uint_u256_18446744073709551615_val
  have hcapP := essey_v3_oracle_pyth.Pyth_oracle.large_uint_u256_18446744073709551615_val
  have h18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  unfold essey_v4.Unpriced.align_to_expo.aborts essey_v4.Unpriced.align_to_expo.aborts.cont_0.cont_0
    essey_v4.Unpriced.align_to_expo.aborts.cont_0.cont_0.cont_0
    essey_v4.Unpriced.align_to_expo.aborts.cont_0.cont_0.cont_0.cont_1
    essey_v4.Unpriced.align_to_expo.aborts.cont_0.cont_0.cont_0.cont_0 at h
  unfold essey_v3_oracle_pyth.Pyth_oracle.align_to_expo.aborts
    essey_v3_oracle_pyth.Pyth_oracle.align_to_expo.aborts.cont_0.cont_0
    essey_v3_oracle_pyth.Pyth_oracle.align_to_expo.aborts.cont_0.cont_0.cont_0
    essey_v3_oracle_pyth.Pyth_oracle.align_to_expo.aborts.cont_0.cont_0.cont_0.cont_0
    essey_v3_oracle_pyth.Pyth_oracle.align_to_expo essey_v3_oracle_pyth.Pyth_oracle.align_to_expo.cont_0
    essey_v4.Unpriced.align_to_expo essey_v4.Unpriced.align_to_expo.cont_0.cont_0
  simp only [essey_v3_oracle_pyth.Pyth_oracle.pow10, essey_v4.Unpriced.pow10,
    essey_v3_oracle_pyth.Pyth_oracle.pow10.aborts, essey_v4.Unpriced.pow10.aborts] at h ⊢
  by_cases hft : BoundedNat.eq f t = true
  · simp [hft]
  · have hne : f.val ≠ t.val := fun he => hft ((bn_eq_iff f t).mpr he)
    simp only [hft, Bool.false_eq_true, if_false] at h ⊢
    by_cases hgt : BoundedNat.gt f t = true
    · have hlt : t.val < f.val := (bn_gt_iff f t).mp hgt
      have hsa : BoundedNat.sub_aborts f t = false := (bn_sub_aborts_eq_false_iff_le f t).mpr (by omega)
      simp only [hgt, hsa, if_true, Bool.false_eq_true, if_false] at h ⊢
      generalize BoundedNat.sub f t = d at h ⊢
      obtain ⟨F, hF⟩ : ∃ F, F = _root_.U256.pow (10 : BoundedNat (2^256)) (BoundedNat.convert d) := ⟨_, rfl⟩
      obtain ⟨FA, hFA⟩ : ∃ FA, FA = _root_.U256.pow.aborts (10 : BoundedNat (2^256)) (BoundedNat.convert d) :=
        ⟨_, rfl⟩
      simp only [← hF, ← hFA] at h ⊢
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = BoundedNat.div (BoundedNat.convert m : BoundedNat (2^256)) F := ⟨_, rfl⟩
      obtain ⟨R, hR⟩ : ∃ R, R = BoundedNat.div (BoundedNat.sub
        (BoundedNat.add (BoundedNat.convert c : BoundedNat (2^256)) F) (1 : BoundedNat (2^256))) F := ⟨_, rfl⟩
      simp only [← hQ, ← hR] at h ⊢
      clear hF hFA hQ hR
      by_cases hd : d.val ≤ 18
      · have hg : BoundedNat.gt d (18 : BoundedNat (2^64)) = false := (bn_gt_eq_false_iff_le _ _).mpr hd
        have hle : BoundedNat.le d (18 : BoundedNat (2^64)) = true := (bn_le_iff _ _).mpr hd
        simp only [hg, hle, if_true, Bool.false_eq_true, if_false] at h ⊢
        by_cases a1 : BoundedNat.convert_aborts (bound_to := 2^8) d = true
        · simp [a1] at h
        cases FA with
        | Aborted c0 => simp [a1] at h
        | NoAbort =>
          by_cases a2 : BoundedNat.div_aborts (BoundedNat.convert m : BoundedNat (2^256)) F = true
          · simp [a1, a2] at h
          by_cases a3 : BoundedNat.convert_aborts (bound_to := 2^64) Q = true
          · simp [a1, a2, a3] at h
          by_cases a4 : BoundedNat.add_aborts (BoundedNat.convert c : BoundedNat (2^256)) F = true
          · simp [a1, a2, a3, a4] at h
          by_cases a5 : BoundedNat.sub_aborts (BoundedNat.add (BoundedNat.convert c : BoundedNat (2^256)) F)
              (1 : BoundedNat (2^256)) = true
          · simp [a1, a2, a3, a4, a5] at h
          by_cases a6 : BoundedNat.div_aborts (BoundedNat.sub
              (BoundedNat.add (BoundedNat.convert c : BoundedNat (2^256)) F) (1 : BoundedNat (2^256))) F = true
          · exact absurd a6 a2
          by_cases a7 : BoundedNat.convert_aborts (bound_to := 2^64) R = true
          · simp [a1, a2, a3, a4, a5, a7] at h
          simp [a1, a2, a3, a4, a5, a7, le_cap_of_fits Q a3, le_cap_of_fits R a7]
      · have hg : BoundedNat.gt d (18 : BoundedNat (2^64)) = true := (bn_gt_iff _ _).mpr (by omega)
        have hle : BoundedNat.le d (18 : BoundedNat (2^64)) = false := (bn_le_eq_false_iff_lt _ _).mpr (by omega)
        simp [hg, hle]
    · have hlt : f.val < t.val := by
        have := (bn_gt_eq_false_iff_le f t).mp (Bool.eq_false_iff.mpr hgt)
        omega
      have hl : BoundedNat.lt f t = true := (bn_lt_iff f t).mpr hlt
      simp only [hgt, hl, if_true, Bool.false_eq_true, if_false] at h ⊢
      generalize BoundedNat.sub t f = d at h ⊢
      obtain ⟨F, hF⟩ : ∃ F, F = _root_.U256.pow (10 : BoundedNat (2^256)) (BoundedNat.convert d) := ⟨_, rfl⟩
      obtain ⟨FA, hFA⟩ : ∃ FA, FA = _root_.U256.pow.aborts (10 : BoundedNat (2^256)) (BoundedNat.convert d) :=
        ⟨_, rfl⟩
      simp only [← hF, ← hFA] at h ⊢
      obtain ⟨X, hX⟩ : ∃ X, X = BoundedNat.mul (BoundedNat.convert m : BoundedNat (2^256)) F := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = BoundedNat.mul (BoundedNat.convert c : BoundedNat (2^256)) F := ⟨_, rfl⟩
      simp only [← hX, ← hY] at h ⊢
      clear hF hFA hX hY
      by_cases hd : d.val ≤ 18
      · have hg : BoundedNat.gt d (18 : BoundedNat (2^64)) = false := (bn_gt_eq_false_iff_le _ _).mpr hd
        have hle : BoundedNat.le d (18 : BoundedNat (2^64)) = true := (bn_le_iff _ _).mpr hd
        simp only [hg, hle, if_true, Bool.false_eq_true, if_false] at h ⊢
        by_cases a1 : BoundedNat.convert_aborts (bound_to := 2^8) d = true
        · simp [a1] at h
        cases FA with
        | Aborted c0 => simp [a1] at h
        | NoAbort =>
          by_cases a2 : BoundedNat.mul_aborts (BoundedNat.convert m : BoundedNat (2^256)) F = true
          · simp [a1, a2] at h
          by_cases a3 : BoundedNat.mul_aborts (BoundedNat.convert c : BoundedNat (2^256)) F = true
          · simp [a1, a2, a3] at h
          cases hx : BoundedNat.gt X essey_v4.Unpriced.large_uint_u256_18446744073709551615
          · cases hy : BoundedNat.gt Y essey_v4.Unpriced.large_uint_u256_18446744073709551615
            · simp [a1, a2, a3, hx, hy, cap_le_iff_not_gt, fits_of_le_cap X hx, fits_of_le_cap Y hy]
            · simp [a1, a2, a3, hx, hy, cap_le_iff_not_gt]
          · simp [a1, a2, a3, hx, cap_le_iff_not_gt]
      · have hg : BoundedNat.gt d (18 : BoundedNat (2^64)) = true := (bn_gt_iff _ _).mpr (by omega)
        have hle : BoundedNat.le d (18 : BoundedNat (2^64)) = false := (bn_le_eq_false_iff_lt _ _).mpr (by omega)
        simp [hg, hle]

/-- A5 on a forward Pyth market: where the mirror `unpriced::forward_refused` returns, it is true exactly when
`pyth_oracle::from_prices` would abort on the same two prices and clock. -/
theorem forward_mirror (fid : _root_.Object.ID) (spot ema : PythProCompatible.Price.Price)
    (clock : _root_.Clock.Clock)
    (h : essey_v4.Unpriced.forward_refused.aborts spot ema clock = .NoAbort) :
    essey_v4.Unpriced.forward_refused spot ema clock = true ↔
      essey_v3_oracle_pyth.Pyth_oracle.from_prices.aborts fid spot ema clock ≠ .NoAbort := by
  unfold essey_v4.Unpriced.forward_refused.aborts essey_v4.Unpriced.forward_refused.aborts.cont_0
    essey_v4.Unpriced.forward_refused.aborts.cont_0.cont_0
    essey_v4.Unpriced.forward_refused.aborts.cont_0.cont_0.cont_0 at h
  unfold essey_v4.Unpriced.forward_refused essey_v3_oracle_pyth.Pyth_oracle.from_prices.aborts
    essey_v3_oracle_pyth.Pyth_oracle.from_prices.aborts.cont_0
    essey_v3_oracle_pyth.Pyth_oracle.from_prices.aborts.cont_0.cont_0
  simp only [PythProCompatible.Price.get_expo.aborts, PythProCompatible.Price.get_price.aborts,
    PythProCompatible.Price.get_conf.aborts, PythProCompatible.Price.get_timestamp.aborts,
    PythProCompatible.I64.get_is_negative.aborts, p_magnitude_no_abort, u_magnitude_no_abort,
    p_magnitude_eq, u_magnitude_eq, PythProCompatible.Price.get_expo, PythProCompatible.Price.get_price,
    PythProCompatible.Price.get_conf, PythProCompatible.Price.get_timestamp,
    PythProCompatible.I64.get_is_negative] at h ⊢
  cases hs : spot.expo.negative <;> cases he : ema.expo.negative <;>
    simp only [hs, he, Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true] at h ⊢
  · simpa using new_aborts_of_expo_sign _ _ _ _ _ _ _ _ _ _ _ _ _
  · simpa using new_aborts_of_expo_sign _ _ _ _ _ _ _ _ _ _ _ _ _
  · simp
  · cases ha : essey_v4.Unpriced.align_to_expo.aborts ema.price.magnitude ema.conf ema.expo.magnitude
        spot.expo.magnitude with
    | Aborted c0 => rw [ha] at h; cases h
    | NoAbort =>
      obtain ⟨hiff, hval⟩ := align_mirror _ _ _ _ ha
      rcases hU : essey_v4.Unpriced.align_to_expo ema.price.magnitude ema.conf ema.expo.magnitude
        spot.expo.magnitude with ⟨fits, am, ac⟩
      rw [hU] at hiff hval
      simp only at hiff hval
      cases fits with
      | false =>
        cases hpa : essey_v3_oracle_pyth.Pyth_oracle.align_to_expo.aborts ema.price.magnitude ema.conf
            ema.expo.magnitude spot.expo.magnitude with
        | NoAbort => exact absurd (hiff.mp hpa) (by simp)
        | Aborted c1 => simp
      | true =>
        have hpa := hiff.mpr rfl
        have hpv := hval rfl
        simp only [hpa, hpv, Bool.not_true, Bool.false_eq_true, if_false]
        unfold essey_v4.Unpriced.quote_refused
        simp only [PythProCompatible.Price.get_expo, PythProCompatible.Price.get_price,
          PythProCompatible.Price.get_conf, PythProCompatible.Price.get_timestamp,
          PythProCompatible.I64.get_is_negative, u_magnitude_eq]
        rw [refused_iff, hs]
        exact not_congr (new_returns_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- A5 on a forward Pyth market, at the door: on a market bound to the `PythOracle` witness, where `pyth_down`
returns it is true exactly when the market's reader `pyth_oracle::read` would abort on the same object and clock. -/
theorem pyth_down_forward_iff_reader_aborts (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
    (m : essey_v3_market.Market.Market t0 t1) (obj : _root_.PythProCompatible.Price_info.PriceInfoObject)
    (clock : _root_.Clock.Clock)
    (hfwd : m.oracle ≠ _root_.Type_name.with_original_ids (U := _root_.TyCode)
      essey_v3_oracle_pyth.Pyth_oracle.PythOracleInverse)
    (h : essey_v4.Unpriced.pyth_down.aborts t0 t1 m obj clock = .NoAbort) :
    essey_v4.Unpriced.pyth_down t0 t1 m obj clock = true ↔
      essey_v3_oracle_pyth.Pyth_oracle.read.aborts obj clock ≠ .NoAbort := by
  obtain ⟨ho, hf⟩ := pyth_down_returns_only_if t0 t1 m obj clock h
  have hP : m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode)
      essey_v3_oracle_pyth.Pyth_oracle.PythOracle := by
    rcases ho with ho | ho
    · exact absurd ho hfwd
    · exact ho
  unfold essey_v4.Unpriced.pyth_down.aborts essey_v4.Unpriced.pyth_down.aborts.cont_0.cont_0 at h
  unfold essey_v4.Unpriced.pyth_down essey_v3_oracle_pyth.Pyth_oracle.read.aborts
  simp only [essey_v3_market.Market.oracle_of.aborts, essey_v3_market.Market.oracle_of,
    PythProCompatible.Price_info.get_price_info_from_price_info_object.aborts,
    PythProCompatible.Price_info.get_price_feed.aborts, PythProCompatible.Price_feed.get_price.aborts,
    PythProCompatible.Price_feed.get_ema_price.aborts, hf, beq_self_eq_true] at h ⊢
  have hni : (m.oracle == _root_.Type_name.with_original_ids (U := _root_.TyCode)
      essey_v3_oracle_pyth.Pyth_oracle.PythOracleInverse) = false := by simpa using hfwd
  have hyes : (m.oracle == _root_.Type_name.with_original_ids (U := _root_.TyCode)
      essey_v3_oracle_pyth.Pyth_oracle.PythOracle) = true := by simpa using hP
  simp only [hni, hyes, if_true, if_false, Bool.false_eq_true] at h ⊢
  split at h
  · rename_i hfa
    exact forward_mirror _ _ _ _ hfa
  · cases h

end Proofs.PythFacts
