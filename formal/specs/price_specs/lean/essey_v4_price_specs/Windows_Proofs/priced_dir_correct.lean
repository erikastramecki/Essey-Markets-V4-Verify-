-- sui-lean:proof-source v1
import essey_v4_price_specs.Windows
import Proofs.PricedAction

-- sui-lean:obligation-fingerprint v1 name=priced_dir_correct sha256=75e70274119c266a04e1a137d2b0a9f1a23d51292ddc1ffb1a5dd6d268b421b8
namespace essey_v4_price_specs.Windows_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem priced_dir_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (pool_l : (_root_.essey_v4_pool.Pool.Pool t_tv1)) (pool_c : (_root_.essey_v4_pool.Pool.Pool t_tv0)) (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (r : _root_.essey_v3_market.Price.Reading) (cfg_l : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv1)) (cfg_c : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (prices : (List (BoundedNat (2^64)))) : essey_v4_price_specs.Windows.priced_dir_correct t_tv0 t_tv1 pool_l pool_c m r cfg_l cfg_c prices :=
  by
    unfold essey_v4_price_specs.Windows.priced_dir_correct essey_v4_price_specs.Windows.priced_dir_spec.ensures
    intro hna
    have hno : essey_v4.Action.priced_dir.aborts t_tv0 t_tv1 pool_l pool_c m r cfg_l cfg_c prices = .NoAbort := by
      revert hna
      cases essey_v4.Action.priced_dir.aborts t_tv0 t_tv1 pool_l pool_c m r cfg_l cfg_c prices <;> simp
    obtain ⟨⟨ho, hf⟩, hl, hd, hs, he⟩ :=
      Proofs.PriceFacts.priced_dir_returns_only_if t_tv0 t_tv1 pool_l pool_c m r cfg_l cfg_c prices hno
    have h3 : (3 : BoundedNat (2^64)).val = 3 := rfl
    simp only [Proofs.PriceFacts.spec_in_down_window_eq, Proofs.PriceFacts.spec_in_up_window_eq,
      Proofs.PriceFacts.min_val, bn_eq_decide, essey_v3_market.Market.oracle_of, essey_v3_market.Price.oracle,
      essey_v3_market.Price.feed_id, essey_v3_market.Price.spot, essey_v3_market.Price.ema, h3]
    simp [ho, hf, hl]
    exact ⟨⟨hd, hs⟩, he⟩

end essey_v4_price_specs.Windows_Proofs
export essey_v4_price_specs.Windows_Proofs (priced_dir_correct)

