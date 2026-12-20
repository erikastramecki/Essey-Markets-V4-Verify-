-- sui-lean:proof-source v1
import essey_v4_price_specs.Door
import Proofs.InverseFacts

-- sui-lean:obligation-fingerprint v1 name=pyth_down_asserts_correct sha256=a39e4ae10cee6f847afcb5124fa26ae8a4e84aa41c0cf818bceef078de9c4e5f
namespace essey_v4_price_specs.Door_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem pyth_down_asserts_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (obj : _root_.PythProCompatible.Price_info.PriceInfoObject) (clock : _root_.Clock.Clock) : essey_v4_price_specs.Door.pyth_down_asserts_correct t_tv0 t_tv1 m obj clock :=
  by
    unfold essey_v4_price_specs.Door.pyth_down_asserts_correct essey_v4_price_specs.Door.pyth_down_spec.asserts
    apply Proofs.PriceFacts.aborts_iff_of
    rw [Proofs.InverseFacts.pyth_down_returns_iff]
    simp only [essey_v3_market.Market.oracle_of]
    by_cases h1 : m.oracle = (_root_.Type_name.with_original_ids (U := _root_.TyCode) _root_.essey_v3_oracle_pyth.Pyth_oracle.PythOracleInverse) <;>
      by_cases h2 : m.oracle = (_root_.Type_name.with_original_ids (U := _root_.TyCode) _root_.essey_v3_oracle_pyth.Pyth_oracle.PythOracle) <;>
      by_cases h3 : m.feed_id = (_root_.Object.id _root_.PythProCompatible.Price_info.PriceInfoObject obj) <;> simp [h1, h2, h3]

end essey_v4_price_specs.Door_Proofs
export essey_v4_price_specs.Door_Proofs (pyth_down_asserts_correct)

