-- sui-lean:proof-source v1
import essey_v4_price_specs.Params
import Proofs.ParamsFacts

-- sui-lean:obligation-fingerprint v1 name=cancel_correct sha256=07da7500e1c69a0f9b9d2c81fbc5ed681cb11bb64ebd62ff1637c6e08675ae36
namespace essey_v4_price_specs.Params_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem cancel_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (_admin : _root_.essey_v3_market.Market.MarketAdminCap) (m : (Mutation ((_root_.essey_v3_market.Market.Market t_tv0 t_tv1)))) : essey_v4_price_specs.Params.cancel_correct t_tv0 t_tv1 _admin m :=
  by
    unfold essey_v4_price_specs.Params.cancel_correct essey_v4_price_specs.Params.cancel_spec.requires
      essey_v4_price_specs.Params.cancel_spec.ensures
    intro hreq hna
    have hno : essey_v3_market.Market.cancel.aborts t_tv0 t_tv1 _admin m = .NoAbort := by
      revert hna
      cases essey_v3_market.Market.cancel.aborts t_tv0 t_tv1 _admin m <;> simp
    have hmv : essey_v4_price_specs.Params.market_valid t_tv0 t_tv1 m.val = true := by simpa using hreq
    have hold := Proofs.ParamsFacts.market_valid_params t_tv0 t_tv1 m.val hmv
    obtain ⟨_, hp, hvec, _⟩ := Proofs.ParamsFacts.cancel_step t_tv0 t_tv1 _admin m hno
    generalize essey_v3_market.Market.cancel t_tv0 t_tv1 _admin m = r at hp hvec ⊢
    have hpend := Proofs.ParamsFacts.pending_of_nil t_tv0 t_tv1 r.val hvec
    have hsv0 := (Proofs.ParamsFacts.spec_valid_iff _ _ _ _ _).mpr hold
    unfold essey_v4_price_specs.Params.market_valid
    simp only [essey_v3_market.Market.params, hpend, hp, hsv0, bn_eq_refl]
    simp

end essey_v4_price_specs.Params_Proofs
export essey_v4_price_specs.Params_Proofs (cancel_correct)

