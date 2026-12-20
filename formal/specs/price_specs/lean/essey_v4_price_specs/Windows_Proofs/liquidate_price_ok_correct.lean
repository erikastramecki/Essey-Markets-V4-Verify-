-- sui-lean:proof-source v1
import essey_v4_price_specs.Windows
import Proofs.PriceFacts

-- sui-lean:obligation-fingerprint v1 name=liquidate_price_ok_correct sha256=bdf500141b8072ad9e1b6cbe5b4076b097b2807da1847390ff507e309fcccde0
namespace essey_v4_price_specs.Windows_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem liquidate_price_ok_correct (r : _root_.essey_v3_market.Price.Reading) (p_spot : BoundedNat (2^64)) (p_ema : BoundedNat (2^64)) : essey_v4_price_specs.Windows.liquidate_price_ok_correct r p_spot p_ema :=
  by
    unfold essey_v4_price_specs.Windows.liquidate_price_ok_correct
      essey_v4_price_specs.Windows.liquidate_price_ok_spec.ensures
    simp only [Proofs.PriceFacts.liquidate_price_ok_eq, Proofs.PriceFacts.spec_in_up_window_eq,
      essey_v3_market.Price.spot, essey_v3_market.Price.ema]
    by_cases h : Proofs.PriceFacts.InUp r.spot.val p_spot.val <;> simp [h]

end essey_v4_price_specs.Windows_Proofs
export essey_v4_price_specs.Windows_Proofs (liquidate_price_ok_correct)

