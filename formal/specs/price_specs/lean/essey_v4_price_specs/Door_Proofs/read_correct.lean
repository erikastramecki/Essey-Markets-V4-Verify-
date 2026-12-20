-- sui-lean:proof-source v1
import essey_v4_price_specs.Door
import Proofs.PythFacts

-- sui-lean:obligation-fingerprint v1 name=read_correct sha256=b7bf7490cf4a702edcb5bdedc745133a2ab4d912afa1a31218eacae03390a818
namespace essey_v4_price_specs.Door_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem read_correct (obj : _root_.PythProCompatible.Price_info.PriceInfoObject) (clock : _root_.Clock.Clock) : essey_v4_price_specs.Door.read_correct obj clock :=
  by
    unfold essey_v4_price_specs.Door.read_correct essey_v4_price_specs.Door.pyth_read_spec.ensures
    intro hna
    have hno : essey_v3_oracle_pyth.Pyth_oracle.read.aborts obj clock = .NoAbort := by
      revert hna
      cases essey_v3_oracle_pyth.Pyth_oracle.read.aborts obj clock <;> simp
    obtain ⟨ho, hf⟩ := Proofs.PythFacts.read_stamp obj clock hno
    simp [essey_v3_market.Price.oracle, essey_v3_market.Price.feed_id, ho, hf]

end essey_v4_price_specs.Door_Proofs
export essey_v4_price_specs.Door_Proofs (read_correct)

