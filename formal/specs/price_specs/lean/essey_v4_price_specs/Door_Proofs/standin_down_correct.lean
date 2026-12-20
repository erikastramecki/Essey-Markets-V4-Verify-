-- sui-lean:proof-source v1
import essey_v4_price_specs.Door
import Proofs.DoorFacts

-- sui-lean:obligation-fingerprint v1 name=standin_down_correct sha256=5f1933a338c38344049b5743519f388d664ae0d08a4eddd708e35746493cb132
namespace essey_v4_price_specs.Door_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem standin_down_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (obj : _root_.essey_v3_oracle_local.Standin.PriceInfoObject) (clock : _root_.Clock.Clock) : essey_v4_price_specs.Door.standin_down_correct t_tv0 t_tv1 m obj clock :=
  by
    unfold essey_v4_price_specs.Door.standin_down_correct essey_v4_price_specs.Door.standin_down_spec.asserts
      essey_v4_price_specs.Door.standin_down_spec.ensures
    intro ha
    have hno : essey_v4.Unpriced.standin_down.aborts t_tv0 t_tv1 m obj clock = .NoAbort := by
      rw [Proofs.DoorFacts.standin_down_returns_iff]
      simp only [essey_v3_market.Market.oracle_of] at ha
      by_cases h1 : m.oracle = (_root_.Type_name.with_original_ids (U := _root_.TyCode) _root_.essey_v3_oracle_local.Standin_oracle.StandinOracle) <;>
        by_cases h2 : m.feed_id = (_root_.Object.id _root_.essey_v3_oracle_local.Standin.PriceInfoObject obj) <;> simp_all
    have hd := Proofs.DoorFacts.standin_down_iff t_tv0 t_tv1 m obj clock hno
    have hacc : _ ↔ Proofs.PriceFacts.StandinAccepts obj ((_root_.Clock.timestamp_ms clock).val / 1000) :=
      Proofs.PriceFacts.accepted_iff obj.price_info.price_feed.price.price.negative
        obj.price_info.price_feed.price.price.magnitude obj.price_info.price_feed.price.conf
        obj.price_info.price_feed.price.timestamp obj.price_info.price_feed.ema_price.price.negative
        obj.price_info.price_feed.ema_price.price.magnitude obj.price_info.price_feed.ema_price.conf
        obj.price_info.price_feed.ema_price.timestamp obj.price_info.price_feed.price.expo.negative
        obj.price_info.price_feed.price.expo.magnitude
        (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64)))
    simp only [essey_v3_oracle_local.Standin.price_info, essey_v3_oracle_local.Standin.spot,
      essey_v3_oracle_local.Standin.ema, essey_v3_oracle_local.Standin.is_negative,
      essey_v3_oracle_local.Standin.magnitude, essey_v3_oracle_local.Standin.conf,
      essey_v3_oracle_local.Standin.timestamp, essey_v3_oracle_local.Standin.expo_negative,
      essey_v3_oracle_local.Standin.expo_magnitude]
    by_cases hS : Proofs.PriceFacts.StandinAccepts obj ((_root_.Clock.timestamp_ms clock).val / 1000)
    · have h1 := hacc.mpr hS
      have h2 : essey_v4.Unpriced.standin_down t_tv0 t_tv1 m obj clock = false := by
        cases hsd : essey_v4.Unpriced.standin_down t_tv0 t_tv1 m obj clock with
        | false => rfl
        | true => exact absurd hS (hd.mp hsd)
      simp [h1, h2]
    · have h1 : _ = false := Bool.eq_false_iff.mpr (fun h => hS (hacc.mp h))
      have h2 := hd.mpr hS
      simp [h1, h2]

end essey_v4_price_specs.Door_Proofs
export essey_v4_price_specs.Door_Proofs (standin_down_correct)

