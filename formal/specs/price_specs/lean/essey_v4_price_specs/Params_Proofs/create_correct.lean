-- sui-lean:proof-source v1
import essey_v4_price_specs.Params
import Proofs.ParamsFacts

-- sui-lean:obligation-fingerprint v1 name=create_correct sha256=377dc6162f0f867be3e907a7733e3ed151b44c3e70c67a3d39af5765c823ab4a
namespace essey_v4_price_specs.Params_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem create_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (t_tv2 : Type) [DecidableEq t_tv2] [Inhabited t_tv2] [HasCode _root_.TyCode t_tv2] (_admin : _root_.essey_v3_market.Market.MarketAdminCap) (registry : (Mutation _root_.essey_v3_market.Market.Registry)) (c_currency : (_root_.Coin_registry.Currency t_tv0)) (l_currency : (_root_.Coin_registry.Currency t_tv1)) (feed_id : _root_.Object.ID) (pool_c : _root_.Object.ID) (pool_l : _root_.Object.ID) (ltv_bps : BoundedNat (2^64)) (liq_bps : BoundedNat (2^64)) (bonus_bps : BoundedNat (2^64)) (keeper_liq_bps : BoundedNat (2^64)) (keeper_default_bps : BoundedNat (2^64)) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) : essey_v4_price_specs.Params.create_correct t_tv0 t_tv1 t_tv2 _admin registry c_currency l_currency feed_id pool_c pool_l ltv_bps liq_bps bonus_bps keeper_liq_bps keeper_default_bps ctx world :=
  by
    unfold essey_v4_price_specs.Params.create_correct essey_v4_price_specs.Params.create_spec.ensures
    intro _ _ hna
    have hno : essey_v3_market.Market.create.aborts t_tv0 t_tv1 t_tv2 _admin registry c_currency l_currency feed_id
        pool_c pool_l ltv_bps liq_bps bonus_bps keeper_liq_bps keeper_default_bps ctx world = .NoAbort := by
      revert hna
      cases essey_v3_market.Market.create.aborts t_tv0 t_tv1 t_tv2 _admin registry c_currency l_currency feed_id
        pool_c pool_l ltv_bps liq_bps bonus_bps keeper_liq_bps keeper_default_bps ctx world <;> simp
    obtain ⟨hl, hv, hp, hc, hd⟩ := Proofs.ParamsFacts.create_returns_only_if t_tv0 t_tv1 t_tv2 _admin registry
      c_currency l_currency feed_id pool_c pool_l ltv_bps liq_bps bonus_bps keeper_liq_bps keeper_default_bps ctx world
      hno
    have hvalid := (Proofs.ParamsFacts.spec_valid_iff ltv_bps liq_bps bonus_bps keeper_liq_bps
      keeper_default_bps).mpr ((Proofs.ParamsFacts.validate_returns_iff _).mp hv)
    simp [hl, hvalid, hp, hc, hd]

end essey_v4_price_specs.Params_Proofs
export essey_v4_price_specs.Params_Proofs (create_correct)

