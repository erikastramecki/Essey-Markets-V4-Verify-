-- sui-lean:proof-source v1
import essey_v4_price_specs.Params
import Proofs.ParamsFacts

-- sui-lean:obligation-fingerprint v1 name=propose_correct sha256=44db47ba1eba7fb6434b998323904a7293294f38bb066b4e3a4ee044d0fd21f9
namespace essey_v4_price_specs.Params_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem propose_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (_admin : _root_.essey_v3_market.Market.MarketAdminCap) (m : (Mutation ((_root_.essey_v3_market.Market.Market t_tv0 t_tv1)))) (ltv_bps : BoundedNat (2^64)) (liq_bps : BoundedNat (2^64)) (bonus_bps : BoundedNat (2^64)) (keeper_liq_bps : BoundedNat (2^64)) (keeper_default_bps : BoundedNat (2^64)) (clock : _root_.Clock.Clock) : essey_v4_price_specs.Params.propose_correct t_tv0 t_tv1 _admin m ltv_bps liq_bps bonus_bps keeper_liq_bps keeper_default_bps clock :=
  by
    unfold essey_v4_price_specs.Params.propose_correct essey_v4_price_specs.Params.propose_spec.requires
      essey_v4_price_specs.Params.propose_spec.ensures
    intro hreq hna
    have hno : essey_v3_market.Market.propose.aborts t_tv0 t_tv1 _admin m ltv_bps liq_bps bonus_bps keeper_liq_bps
        keeper_default_bps clock = .NoAbort := by
      revert hna
      cases essey_v3_market.Market.propose.aborts t_tv0 t_tv1 _admin m ltv_bps liq_bps bonus_bps keeper_liq_bps
        keeper_default_bps clock <;> simp
    have hmv : essey_v4_price_specs.Params.market_valid t_tv0 t_tv1 m.val = true := by simpa using hreq
    have hold := Proofs.ParamsFacts.market_valid_params t_tv0 t_tv1 m.val hmv
    obtain ⟨hv, hp, hvec, heff, _⟩ := Proofs.ParamsFacts.propose_step t_tv0 t_tv1 _admin m ltv_bps liq_bps bonus_bps
      keeper_liq_bps keeper_default_bps clock hno
    generalize essey_v3_market.Market.propose t_tv0 t_tv1 _admin m ltv_bps liq_bps bonus_bps keeper_liq_bps
      keeper_default_bps clock = r at hp hvec heff ⊢
    have hpend := Proofs.ParamsFacts.pending_of_singleton t_tv0 t_tv1 r.val _ hvec
    have hsv := (Proofs.ParamsFacts.spec_valid_iff ltv_bps liq_bps bonus_bps keeper_liq_bps keeper_default_bps).mpr hv
    have hsv0 := (Proofs.ParamsFacts.spec_valid_iff _ _ _ _ _).mpr hold
    have hts := (_root_.Clock.timestamp_ms clock).property
    have hat : BoundedNat.eq (BoundedNat.convert r.val.effective_at_ms : BoundedNat (2^128))
        (BoundedNat.add (BoundedNat.convert (_root_.Clock.timestamp_ms clock) : BoundedNat (2^128))
          essey_v4_price_specs.Params.large_uint_u128_172800000) = true := by
      rw [bn_eq_iff, Proofs.PriceFacts.c128, heff,
        Proofs.PriceFacts.add128 _ _ (by
          rw [Proofs.PriceFacts.c128, essey_v4_price_specs.Params.large_uint_u128_172800000_val]; omega),
        Proofs.PriceFacts.c128, essey_v4_price_specs.Params.large_uint_u128_172800000_val]
    unfold essey_v4_price_specs.Params.market_valid
    simp only [essey_v3_market.Market.params, hpend, hp, hat, hsv, hsv0, bn_eq_refl]
    simp

end essey_v4_price_specs.Params_Proofs
export essey_v4_price_specs.Params_Proofs (propose_correct)

