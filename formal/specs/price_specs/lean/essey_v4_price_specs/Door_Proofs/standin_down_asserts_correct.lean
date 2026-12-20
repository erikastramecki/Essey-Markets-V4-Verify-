-- sui-lean:proof-source v1
import essey_v4_price_specs.Door
import Proofs.DoorFacts

-- sui-lean:obligation-fingerprint v1 name=standin_down_asserts_correct sha256=ea9260cdeab3b2579a94a3933e81094241180a1afa6303be73a6dd40c2c32ba1
namespace essey_v4_price_specs.Door_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem standin_down_asserts_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (obj : _root_.essey_v3_oracle_local.Standin.PriceInfoObject) (clock : _root_.Clock.Clock) : essey_v4_price_specs.Door.standin_down_asserts_correct t_tv0 t_tv1 m obj clock :=
  by
    unfold essey_v4_price_specs.Door.standin_down_asserts_correct essey_v4_price_specs.Door.standin_down_spec.asserts
    apply Proofs.PriceFacts.aborts_iff_of
    rw [Proofs.DoorFacts.standin_down_returns_iff]
    simp only [essey_v3_market.Market.oracle_of]
    by_cases h1 : m.oracle = (_root_.Type_name.with_original_ids (U := _root_.TyCode) _root_.essey_v3_oracle_local.Standin_oracle.StandinOracle) <;>
      by_cases h2 : m.feed_id = (_root_.Object.id _root_.essey_v3_oracle_local.Standin.PriceInfoObject obj) <;> simp [h1, h2]

end essey_v4_price_specs.Door_Proofs
export essey_v4_price_specs.Door_Proofs (standin_down_asserts_correct)

