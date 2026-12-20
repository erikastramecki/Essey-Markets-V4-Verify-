-- sui-lean:proof-source v1
import essey_v4_price_specs.Windows
import Proofs.PriceFacts

-- sui-lean:obligation-fingerprint v1 name=assert_reading_asserts_correct sha256=79ae050807722db64aff0db8a9a387938d88a697baf3504c2ce209a9028eb798
namespace essey_v4_price_specs.Windows_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem assert_reading_asserts_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (r : _root_.essey_v3_market.Price.Reading) : essey_v4_price_specs.Windows.assert_reading_asserts_correct t_tv0 t_tv1 m r :=
  by
    unfold essey_v4_price_specs.Windows.assert_reading_asserts_correct
      essey_v4_price_specs.Windows.assert_reading_spec.asserts
    apply Proofs.PriceFacts.aborts_iff_of
    rw [Proofs.PriceFacts.assert_reading_returns_iff]
    simp only [essey_v3_market.Market.oracle_of, essey_v3_market.Price.oracle, essey_v3_market.Price.feed_id]
    by_cases h1 : r.oracle = m.oracle <;> by_cases h2 : r.feed_id = m.feed_id <;> simp [h1, h2]

end essey_v4_price_specs.Windows_Proofs
export essey_v4_price_specs.Windows_Proofs (assert_reading_asserts_correct)

