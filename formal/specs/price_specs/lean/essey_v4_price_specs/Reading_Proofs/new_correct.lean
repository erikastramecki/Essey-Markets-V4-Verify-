-- sui-lean:proof-source v1
import essey_v4_price_specs.Reading
import Proofs.PriceFacts

-- sui-lean:obligation-fingerprint v1 name=new_correct sha256=2354bc996c504941ca37c8b4b7e45573a7f4a9a6ebbc1f7bdc6c2bd770b29e6f
namespace essey_v4_price_specs.Reading_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem new_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (_witness : t_tv0) (feed_id : _root_.Object.ID) (spot_negative : Bool) (spot : BoundedNat (2^64)) (spot_conf : BoundedNat (2^64)) (spot_publish_s : BoundedNat (2^64)) (ema_negative : Bool) (ema : BoundedNat (2^64)) (ema_conf : BoundedNat (2^64)) (ema_publish_s : BoundedNat (2^64)) (expo_negative : Bool) (expo : BoundedNat (2^64)) (clock : _root_.Clock.Clock) : essey_v4_price_specs.Reading.new_correct t_tv0 _witness feed_id spot_negative spot spot_conf spot_publish_s ema_negative ema ema_conf ema_publish_s expo_negative expo clock :=
  by
    unfold essey_v4_price_specs.Reading.new_correct essey_v4_price_specs.Reading.new_spec.asserts
      essey_v4_price_specs.Reading.new_spec.ensures
    intro ha
    have hA := (Proofs.PriceFacts.accepted_iff spot_negative spot spot_conf spot_publish_s ema_negative ema ema_conf
      ema_publish_s expo_negative expo
      (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64)))).mp ha
    have hr := (Proofs.PriceFacts.new_returns_iff t_tv0 _witness feed_id spot_negative spot spot_conf spot_publish_s
      ema_negative ema ema_conf ema_publish_s expo_negative expo clock).mpr hA
    simp only [Proofs.PriceFacts.new_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr, essey_v3_market.Price.oracle,
      essey_v3_market.Price.feed_id, essey_v3_market.Price.spot, essey_v3_market.Price.ema,
      essey_v3_market.Price.expo, essey_v3_market.Price.publish_s,
      Proofs.PriceFacts.expo_roundtrip expo hA.2.2.2.2.2.1]
    simp [BoundedNat.eq]

end essey_v4_price_specs.Reading_Proofs
export essey_v4_price_specs.Reading_Proofs (new_correct)

