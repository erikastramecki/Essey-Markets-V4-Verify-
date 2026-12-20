-- sui-lean:proof-source v1
import essey_v4_price_specs.Door
import Proofs.InverseFacts

-- sui-lean:obligation-fingerprint v1 name=read_inverse_correct sha256=a6b29e41e258703e367955fbeb8552c178572fa23c9cc0dd982881759d0868b9
namespace essey_v4_price_specs.Door_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem read_inverse_correct (obj : _root_.PythProCompatible.Price_info.PriceInfoObject) (clock : _root_.Clock.Clock) : essey_v4_price_specs.Door.read_inverse_correct obj clock :=
  by
    unfold essey_v4_price_specs.Door.read_inverse_correct essey_v4_price_specs.Door.pyth_read_inverse_spec.ensures
    intro hna
    have hno : essey_v3_oracle_pyth.Pyth_oracle.read_inverse.aborts obj clock = .NoAbort := by
      revert hna
      cases essey_v3_oracle_pyth.Pyth_oracle.read_inverse.aborts obj clock <;> simp
    obtain ⟨ho, hf⟩ := Proofs.InverseFacts.read_inverse_stamp obj clock hno
    simp [essey_v3_market.Price.oracle, essey_v3_market.Price.feed_id, ho, hf]

end essey_v4_price_specs.Door_Proofs
export essey_v4_price_specs.Door_Proofs (read_inverse_correct)

