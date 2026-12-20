-- sui-lean:proof-source v1
import essey_v4_price_specs.Reading
import Proofs.PriceFacts

-- sui-lean:obligation-fingerprint v1 name=new_asserts_correct sha256=e582264787104199711d2f582fa9c9b2840f85af498b400a580c43173ded4367
namespace essey_v4_price_specs.Reading_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem new_asserts_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (_witness : t_tv0) (feed_id : _root_.Object.ID) (spot_negative : Bool) (spot : BoundedNat (2^64)) (spot_conf : BoundedNat (2^64)) (spot_publish_s : BoundedNat (2^64)) (ema_negative : Bool) (ema : BoundedNat (2^64)) (ema_conf : BoundedNat (2^64)) (ema_publish_s : BoundedNat (2^64)) (expo_negative : Bool) (expo : BoundedNat (2^64)) (clock : _root_.Clock.Clock) : essey_v4_price_specs.Reading.new_asserts_correct t_tv0 _witness feed_id spot_negative spot spot_conf spot_publish_s ema_negative ema ema_conf ema_publish_s expo_negative expo clock :=
  by
    unfold essey_v4_price_specs.Reading.new_asserts_correct essey_v4_price_specs.Reading.new_spec.asserts
    exact Proofs.PriceFacts.aborts_iff_of
      ((Proofs.PriceFacts.new_returns_iff t_tv0 _witness feed_id spot_negative spot spot_conf spot_publish_s
        ema_negative ema ema_conf ema_publish_s expo_negative expo clock).trans
      (Proofs.PriceFacts.accepted_iff spot_negative spot spot_conf spot_publish_s ema_negative ema ema_conf
        ema_publish_s expo_negative expo
        (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64)))).symm)

end essey_v4_price_specs.Reading_Proofs
export essey_v4_price_specs.Reading_Proofs (new_asserts_correct)

