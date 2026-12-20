-- sui-lean:proof-source v1
import essey_v4_price_specs.Windows
import Proofs.PriceFacts

-- sui-lean:obligation-fingerprint v1 name=open_price_ok_correct sha256=fb26b1878dd97d3612f28792cb57e8fa17807db59a5f7b699beca1c8ac336081
namespace essey_v4_price_specs.Windows_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem open_price_ok_correct (r : _root_.essey_v3_market.Price.Reading) (p_spot : BoundedNat (2^64)) (p_ema : BoundedNat (2^64)) : essey_v4_price_specs.Windows.open_price_ok_correct r p_spot p_ema :=
  by
    unfold essey_v4_price_specs.Windows.open_price_ok_correct essey_v4_price_specs.Windows.open_price_ok_spec.ensures
    simp only [Proofs.PriceFacts.open_price_ok_eq, Proofs.PriceFacts.spec_in_down_window_eq,
      Proofs.PriceFacts.min_val, bn_eq_decide, essey_v3_market.Price.spot, essey_v3_market.Price.ema]
    by_cases h : p_spot.val = p_ema.val <;> simp [h]

end essey_v4_price_specs.Windows_Proofs
export essey_v4_price_specs.Windows_Proofs (open_price_ok_correct)

