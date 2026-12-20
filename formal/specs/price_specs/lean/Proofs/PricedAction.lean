import Proofs.InverseFacts

/-! The priced lane end to end: a priced action reaches `priced_dir` with a `Reading` an oracle package built in
the same transaction. These theorems join the reader with the window check. -/
namespace Proofs.PricedAction

open Proofs.PriceFacts Proofs.DoorFacts essey_v4 essey_v3_market essey_v3_oracle_local

variable (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
variable (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]

/-- A stale reading aborts with 45_001 (`E_STALE`) once the sign and exponent checks pass. -/
theorem new_stale_code (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] (w : t)
    (fid : _root_.Object.ID) (s sc sp e ec ep x : BoundedNat (2^64)) (clock : _root_.Clock.Clock)
    (hs : 0 < s.val) (he : 0 < e.val) (hx : x.val ≤ 18)
    (hst : ¬ (((_root_.Clock.timestamp_ms clock).val / 1000 ≤ sp.val + 300 ∧
        sp.val ≤ (_root_.Clock.timestamp_ms clock).val / 1000 + 300) ∧
      ((_root_.Clock.timestamp_ms clock).val / 1000 ≤ ep.val + 300 ∧
        ep.val ≤ (_root_.Clock.timestamp_ms clock).val / 1000 + 300))) :
    Price.new.aborts t w fid false s sc sp false e ec ep true x clock
      = .Aborted { code := Price.large_uint_u64_45001 } := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  have hdiv : ∀ a : BoundedNat (2^64), BoundedNat.div_aborts a (1000 : BoundedNat (2^64)) = false := fun _ => rfl
  have hnow : (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64))).val
      = (_root_.Clock.timestamp_ms clock).val / 1000 := rfl
  unfold Price.new.aborts Price.new.aborts.cont_0.cont_0.cont_0
  simp only [_root_.Clock.timestamp_ms.aborts, hdiv, diff_no_abort, diff_le_300]
  simp only [bn_gt_decide_lt, bn_le_decide, h0, h18, hnow]
  simp only [hs, he, hx, decide_true, Bool.not_false, if_true, Bool.false_eq_true, if_false]
  by_cases h1 : (_root_.Clock.timestamp_ms clock).val / 1000 ≤ sp.val + 300 ∧
      sp.val ≤ (_root_.Clock.timestamp_ms clock).val / 1000 + 300
  · have h2 : ¬ ((_root_.Clock.timestamp_ms clock).val / 1000 ≤ ep.val + 300 ∧
        ep.val ≤ (_root_.Clock.timestamp_ms clock).val / 1000 + 300) := fun h => hst ⟨h1, h⟩
    simp [h1, h2]
  · simp [h1]

/-- A3 + V3 for any oracle witness: if `price::new` built the reading and `priced_dir` returns on it, then the
arguments passed the acceptance rule at this clock (both publish times within 300 s), the market is bound to that
witness type and feed id, and the three claimed prices sit inside the windows of the reading's own prices. -/
theorem priced_dir_on_new_reading (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] (w : t)
    (fid : _root_.Object.ID) (sn : Bool) (s sc sp : BoundedNat (2^64)) (en : Bool) (e ec ep : BoundedNat (2^64))
    (xn : Bool) (x : BoundedNat (2^64)) (clock : _root_.Clock.Clock)
    (pool_l : _root_.essey_v4_pool.Pool.Pool t1) (pool_c : _root_.essey_v4_pool.Pool.Pool t0)
    (m : Market.Market t0 t1) (cfg_l : _root_.essey_v3_config.Fee_config.FeeConfig t1)
    (cfg_c : _root_.essey_v3_config.Fee_config.FeeConfig t0) (prices : List (BoundedNat (2^64)))
    (hread : Price.new.aborts t w fid sn s sc sp en e ec ep xn x clock = .NoAbort)
    (hdir : Action.priced_dir.aborts t0 t1 pool_l pool_c m (Price.new t w fid sn s sc sp en e ec ep xn x clock)
      cfg_l cfg_c prices = .NoAbort) :
    Accepts sn s.val sc.val sp.val en e.val ec.val ep.val xn x.val ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
    m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) t ∧ m.feed_id = fid ∧
    (_root_.MoveVector.length (BoundedNat (2^64)) prices).val = 3 ∧
    InDown (min s.val e.val) (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 0).val ∧
    InUp s.val (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 1).val ∧
    InUp e.val (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 2).val := by
  have hacc := (new_returns_iff t w fid sn s sc sp en e ec ep xn x clock).mp hread
  obtain ⟨⟨ho, hf⟩, hl, hd, hu1, hu2⟩ := priced_dir_returns_only_if t0 t1 pool_l pool_c m _ cfg_l cfg_c prices hdir
  rw [new_value t w fid sn s sc sp en e ec ep xn x clock hread] at ho hf hd hu1 hu2
  exact ⟨hacc, ho.symm, hf.symm, hl, hd, hu1, hu2⟩

/-- The stand-in lane: if `standin_oracle::read` returns on the object and `priced_dir` returns on that reading,
the stored feed is accepted at this clock, the market is bound to this stand-in object, and the three claimed
prices sit inside the windows of the prices the object stores. -/
theorem priced_dir_on_standin_reading (obj : Standin.PriceInfoObject) (clock : _root_.Clock.Clock)
    (pool_l : _root_.essey_v4_pool.Pool.Pool t1) (pool_c : _root_.essey_v4_pool.Pool.Pool t0)
    (m : Market.Market t0 t1) (cfg_l : _root_.essey_v3_config.Fee_config.FeeConfig t1)
    (cfg_c : _root_.essey_v3_config.Fee_config.FeeConfig t0) (prices : List (BoundedNat (2^64)))
    (hread : Standin_oracle.read.aborts obj clock = .NoAbort)
    (hdir : Action.priced_dir.aborts t0 t1 pool_l pool_c m (Standin_oracle.read obj clock) cfg_l cfg_c prices
      = .NoAbort) :
    StandinAccepts obj ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
    m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) Standin_oracle.StandinOracle ∧
    m.feed_id = _root_.Object.id Standin.PriceInfoObject obj ∧
    (_root_.MoveVector.length (BoundedNat (2^64)) prices).val = 3 ∧
    InDown (min obj.price_info.price_feed.price.price.magnitude.val
      obj.price_info.price_feed.ema_price.price.magnitude.val)
      (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 0).val ∧
    InUp obj.price_info.price_feed.price.price.magnitude.val
      (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 1).val ∧
    InUp obj.price_info.price_feed.ema_price.price.magnitude.val
      (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 2).val := by
  have hacc := (standin_read_returns_iff obj clock).mp hread
  obtain ⟨⟨ho, hf⟩, hl, hd, hu1, hu2⟩ := priced_dir_returns_only_if t0 t1 pool_l pool_c m _ cfg_l cfg_c prices hdir
  rw [standin_read_value obj clock hread] at ho hf hd hu1 hu2
  exact ⟨hacc, ho.symm, hf.symm, hl, hd, hu1, hu2⟩

/-- A priced action and the unpriced door exclude each other on a stand-in market at one clock: where the reader
returns, `standin_down` is false. -/
theorem standin_reader_returns_door_shut (m : Market.Market t0 t1) (obj : Standin.PriceInfoObject)
    (clock : _root_.Clock.Clock) (hdoor : Unpriced.standin_down.aborts t0 t1 m obj clock = .NoAbort)
    (hread : Standin_oracle.read.aborts obj clock = .NoAbort) :
    Unpriced.standin_down t0 t1 m obj clock = false := by
  cases hd : Unpriced.standin_down t0 t1 m obj clock with
  | false => rfl
  | true => exact absurd hread ((standin_down_iff_reader_aborts t0 t1 m obj clock hdoor).mp hd)

open essey_v3_oracle_pyth in
/-- The Pyth lane: if `pyth_oracle::read` returns on the object and `priced_dir` returns on that reading, the
object's stored quote passed the acceptance rule at this clock (`ForwardAccepts`: stored spot and EMA publish
times, stored spot confidence, EMA magnitude and confidence aligned to the spot exponent), the market is bound to
the `PythOracle` witness and to this object, and the three claimed prices sit inside the windows of the stored
spot magnitude and the aligned EMA magnitude. -/
theorem priced_dir_on_pyth_reading (obj : _root_.PythProCompatible.Price_info.PriceInfoObject)
    (clock : _root_.Clock.Clock) (pool_l : _root_.essey_v4_pool.Pool.Pool t1)
    (pool_c : _root_.essey_v4_pool.Pool.Pool t0) (m : Market.Market t0 t1)
    (cfg_l : _root_.essey_v3_config.Fee_config.FeeConfig t1) (cfg_c : _root_.essey_v3_config.Fee_config.FeeConfig t0)
    (prices : List (BoundedNat (2^64))) (hread : Pyth_oracle.read.aborts obj clock = .NoAbort)
    (hdir : Action.priced_dir.aborts t0 t1 pool_l pool_c m (Pyth_oracle.read obj clock) cfg_l cfg_c prices
      = .NoAbort) :
    Proofs.PythFacts.ForwardAccepts (Proofs.PythFacts.stored_spot obj) (Proofs.PythFacts.stored_ema obj)
      ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
    m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) Pyth_oracle.PythOracle ∧
    m.feed_id = _root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj ∧
    (_root_.MoveVector.length (BoundedNat (2^64)) prices).val = 3 ∧
    InDown (min (Proofs.PythFacts.stored_spot obj).price.magnitude.val
      (Proofs.PythFacts.ForwardArgs (Proofs.PythFacts.stored_spot obj) (Proofs.PythFacts.stored_ema obj)).1.val)
      (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 0).val ∧
    InUp (Proofs.PythFacts.stored_spot obj).price.magnitude.val
      (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 1).val ∧
    InUp (Proofs.PythFacts.ForwardArgs (Proofs.PythFacts.stored_spot obj) (Proofs.PythFacts.stored_ema obj)).1.val
      (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 2).val := by
  obtain ⟨hacc, hv⟩ := Proofs.PythFacts.read_concrete obj clock hread
  obtain ⟨⟨ho, hf⟩, hl, hd, hu1, hu2⟩ := priced_dir_returns_only_if t0 t1 pool_l pool_c m _ cfg_l cfg_c prices hdir
  rw [hv] at ho hf hd hu1 hu2
  exact ⟨hacc, ho.symm, hf.symm, hl, hd, hu1, hu2⟩

open essey_v3_oracle_pyth Proofs.PythFacts Proofs.InverseFacts in
/-- The inverse Pyth lane: if `pyth_oracle::read_inverse` returns on the object and `priced_dir` returns on that
reading, the object's stored quote passed the acceptance rule at this clock (`StoredAccepts`: stored spot and EMA
publish times fresh, both stored confidences within 100 bps, positive prices, spot exponent negative and at most
18), the reading's spot and EMA are either the inverted stored quote at the common exponent (and that inverted
quote passed the rule too) or, when the stored EMA exponent is non-negative or below -18, the stored quote
uninverted, the market is bound to the `PythOracleInverse` witness and to this object, and the three claimed prices
sit inside the windows of the reading's spot and EMA. -/
theorem priced_dir_on_pyth_inverse_reading (obj : _root_.PythProCompatible.Price_info.PriceInfoObject)
    (clock : _root_.Clock.Clock) (pool_l : _root_.essey_v4_pool.Pool.Pool t1)
    (pool_c : _root_.essey_v4_pool.Pool.Pool t0) (m : Market.Market t0 t1)
    (cfg_l : _root_.essey_v3_config.Fee_config.FeeConfig t1) (cfg_c : _root_.essey_v3_config.Fee_config.FeeConfig t0)
    (prices : List (BoundedNat (2^64))) (hread : Pyth_oracle.read_inverse.aborts obj clock = .NoAbort)
    (hdir : Action.priced_dir.aborts t0 t1 pool_l pool_c m (Pyth_oracle.read_inverse obj clock) cfg_l cfg_c prices
      = .NoAbort) :
    StoredAccepts (stored_spot obj) (stored_ema obj) ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
    ((InverseAccepts (stored_spot obj) (stored_ema obj) ((_root_.Clock.timestamp_ms clock).val / 1000) ∧
        (Pyth_oracle.read_inverse obj clock).spot.val = invQ (stored_spot obj) (invX (stored_spot obj) (stored_ema obj)) ∧
        (Pyth_oracle.read_inverse obj clock).ema.val = invQ (stored_ema obj) (invX (stored_spot obj) (stored_ema obj))) ∨
      (((stored_ema obj).expo.negative = false ∨ 18 < (stored_ema obj).expo.magnitude.val) ∧
        (Pyth_oracle.read_inverse obj clock).spot = (stored_spot obj).price.magnitude ∧
        (Pyth_oracle.read_inverse obj clock).ema = (stored_ema obj).price.magnitude)) ∧
    m.oracle = _root_.Type_name.with_original_ids (U := _root_.TyCode) Pyth_oracle.PythOracleInverse ∧
    m.feed_id = _root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj ∧
    (_root_.MoveVector.length (BoundedNat (2^64)) prices).val = 3 ∧
    InDown (min (Pyth_oracle.read_inverse obj clock).spot.val (Pyth_oracle.read_inverse obj clock).ema.val)
      (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 0).val ∧
    InUp (Pyth_oracle.read_inverse obj clock).spot.val (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 1).val ∧
    InUp (Pyth_oracle.read_inverse obj clock).ema.val (_root_.MoveVector.borrow (BoundedNat (2^64)) prices 2).val := by
  obtain ⟨hst, hc⟩ := read_inverse_concrete obj clock hread
  obtain ⟨ho, hf⟩ := read_inverse_stamp obj clock hread
  obtain ⟨⟨ho', hf'⟩, hl, hd, hu1, hu2⟩ := priced_dir_returns_only_if t0 t1 pool_l pool_c m _ cfg_l cfg_c prices hdir
  refine ⟨hst, ?_, ho'.symm.trans ho, hf'.symm.trans hf, hl, hd, hu1, hu2⟩
  rcases hc with ⟨hacc, _, _, hs, he, _⟩ | ⟨hx, hv⟩
  · exact Or.inl ⟨hacc, hs, he⟩
  · rw [hv]
    exact Or.inr ⟨hx, rfl, rfl⟩

end Proofs.PricedAction
