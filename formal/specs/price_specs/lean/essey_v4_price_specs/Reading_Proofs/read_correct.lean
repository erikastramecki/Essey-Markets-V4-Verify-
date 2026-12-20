-- sui-lean:proof-source v1
import essey_v4_price_specs.Reading
import Proofs.PriceFacts

-- sui-lean:obligation-fingerprint v1 name=read_correct sha256=9146af02b3ea308947abc55823f4919683183a4e45b438bd2115a6dbe6f63d53
namespace essey_v4_price_specs.Reading_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem read_correct (obj : _root_.essey_v3_oracle_local.Standin.PriceInfoObject) (clock : _root_.Clock.Clock) : essey_v4_price_specs.Reading.read_correct obj clock :=
  by
    unfold essey_v4_price_specs.Reading.read_correct essey_v4_price_specs.Reading.read_spec.asserts
      essey_v4_price_specs.Reading.read_spec.ensures
    intro ha
    have hA : Proofs.PriceFacts.StandinAccepts obj ((_root_.Clock.timestamp_ms clock).val / 1000) :=
      (Proofs.PriceFacts.accepted_iff _ _ _ _ _ _ _ _ _ _
        (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64)))).mp ha
    have hr := (Proofs.PriceFacts.standin_read_returns_iff obj clock).mpr hA
    simp only [Proofs.PriceFacts.standin_read_value obj clock hr, essey_v3_market.Price.oracle,
      essey_v3_market.Price.feed_id, essey_v3_market.Price.spot, essey_v3_market.Price.ema,
      essey_v3_market.Price.expo, essey_v3_market.Price.publish_s, essey_v3_oracle_local.Standin.price_info,
      essey_v3_oracle_local.Standin.spot, essey_v3_oracle_local.Standin.ema,
      essey_v3_oracle_local.Standin.magnitude, essey_v3_oracle_local.Standin.expo_magnitude,
      essey_v3_oracle_local.Standin.timestamp,
      Proofs.PriceFacts.expo_roundtrip _ hA.2.2.2.2.2.1]
    simp [BoundedNat.eq]

end essey_v4_price_specs.Reading_Proofs
export essey_v4_price_specs.Reading_Proofs (read_correct)

