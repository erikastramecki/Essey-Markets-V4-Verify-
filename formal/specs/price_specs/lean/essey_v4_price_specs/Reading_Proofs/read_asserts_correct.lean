-- sui-lean:proof-source v1
import essey_v4_price_specs.Reading
import Proofs.PriceFacts

-- sui-lean:obligation-fingerprint v1 name=read_asserts_correct sha256=0343d7876420d58ad1e5c05e993aa6fea5c261200e32f482a575bbe40f2eddca
namespace essey_v4_price_specs.Reading_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem read_asserts_correct (obj : _root_.essey_v3_oracle_local.Standin.PriceInfoObject) (clock : _root_.Clock.Clock) : essey_v4_price_specs.Reading.read_asserts_correct obj clock :=
  by
    unfold essey_v4_price_specs.Reading.read_asserts_correct essey_v4_price_specs.Reading.read_spec.asserts
    exact Proofs.PriceFacts.aborts_iff_of
      ((Proofs.PriceFacts.standin_read_returns_iff obj clock).trans
      (Proofs.PriceFacts.accepted_iff _ _ _ _ _ _ _ _ _ _
        (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64)))).symm)

end essey_v4_price_specs.Reading_Proofs
export essey_v4_price_specs.Reading_Proofs (read_asserts_correct)

