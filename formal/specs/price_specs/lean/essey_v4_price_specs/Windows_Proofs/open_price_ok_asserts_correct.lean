-- sui-lean:proof-source v1
import essey_v4_price_specs.Windows
import Proofs.PriceFacts

-- sui-lean:obligation-fingerprint v1 name=open_price_ok_asserts_correct sha256=923b5a7e7d4dc754ef89b5c6ed0b71bf77b57f03ab1080aab310ea1d7d28eb7e
namespace essey_v4_price_specs.Windows_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem open_price_ok_asserts_correct (r : _root_.essey_v3_market.Price.Reading) (p_spot : BoundedNat (2^64)) (p_ema : BoundedNat (2^64)) : essey_v4_price_specs.Windows.open_price_ok_asserts_correct r p_spot p_ema :=
  by
    unfold essey_v4_price_specs.Windows.open_price_ok_asserts_correct
    simp [Proofs.PriceFacts.open_price_ok_no_abort]

end essey_v4_price_specs.Windows_Proofs
export essey_v4_price_specs.Windows_Proofs (open_price_ok_asserts_correct)

