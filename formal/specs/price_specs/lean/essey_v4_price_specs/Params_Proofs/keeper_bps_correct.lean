-- sui-lean:proof-source v1
import essey_v4_price_specs.Params
import Proofs.ParamsFacts

-- sui-lean:obligation-fingerprint v1 name=keeper_bps_correct sha256=a284a6a614c49a358af8735251c0d0ecc8b7f10ff8e4d7a7add921dfb98d123d
namespace essey_v4_price_specs.Params_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem keeper_bps_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (mode : BoundedNat (2^8)) : essey_v4_price_specs.Params.keeper_bps_correct t_tv0 t_tv1 m mode :=
  by
    unfold essey_v4_price_specs.Params.keeper_bps_correct essey_v4_price_specs.Params.keeper_bps_spec.ensures
      essey_v3_market.Market.keeper_bps essey_v3_market.Market.keeper_liq_bps
      essey_v3_market.Market.keeper_default_bps
    dsimp only
    repeat' split
    all_goals simp_all

end essey_v4_price_specs.Params_Proofs
export essey_v4_price_specs.Params_Proofs (keeper_bps_correct)

