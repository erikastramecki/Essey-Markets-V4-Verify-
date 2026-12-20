-- sui-lean:proof-source v1
import essey_v4_price_specs.Windows
import Proofs.PriceFacts

-- sui-lean:obligation-fingerprint v1 name=liquidate_price_ok_asserts_correct sha256=49042a3249ced1f14955f5ae1f84bb6f55fd2ff064382957ff911fdcf21d5d7c
namespace essey_v4_price_specs.Windows_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem liquidate_price_ok_asserts_correct (r : _root_.essey_v3_market.Price.Reading) (p_spot : BoundedNat (2^64)) (p_ema : BoundedNat (2^64)) : essey_v4_price_specs.Windows.liquidate_price_ok_asserts_correct r p_spot p_ema :=
  by
    unfold essey_v4_price_specs.Windows.liquidate_price_ok_asserts_correct
    simp [Proofs.PriceFacts.liquidate_price_ok_no_abort]

end essey_v4_price_specs.Windows_Proofs
export essey_v4_price_specs.Windows_Proofs (liquidate_price_ok_asserts_correct)

