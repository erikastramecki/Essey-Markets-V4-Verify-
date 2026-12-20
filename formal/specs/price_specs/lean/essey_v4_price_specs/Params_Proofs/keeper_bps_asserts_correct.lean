-- sui-lean:proof-source v1
import essey_v4_price_specs.Params
import Proofs.ParamsFacts

-- sui-lean:obligation-fingerprint v1 name=keeper_bps_asserts_correct sha256=c782ac7720ee927632f2c40629212a263c815b5f0f28760398e10b1ccfa5ae02
namespace essey_v4_price_specs.Params_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem keeper_bps_asserts_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (mode : BoundedNat (2^8)) : essey_v4_price_specs.Params.keeper_bps_asserts_correct t_tv0 t_tv1 m mode :=
  by
    unfold essey_v4_price_specs.Params.keeper_bps_asserts_correct
    simp [essey_v3_market.Market.keeper_bps.aborts]

end essey_v4_price_specs.Params_Proofs
export essey_v4_price_specs.Params_Proofs (keeper_bps_asserts_correct)

