-- sui-lean:proof-source v1
import essey_v4_price_specs.Params
import Proofs.ParamsFacts

-- sui-lean:obligation-fingerprint v1 name=commit_correct sha256=15e0b51fc726db757ed9dfa0ec999a043e59edacf3eb1d35de472eb238681774
namespace essey_v4_price_specs.Params_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem commit_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (_admin : _root_.essey_v3_market.Market.MarketAdminCap) (m : (Mutation ((_root_.essey_v3_market.Market.Market t_tv0 t_tv1)))) (clock : _root_.Clock.Clock) : essey_v4_price_specs.Params.commit_correct t_tv0 t_tv1 _admin m clock :=
  by
    unfold essey_v4_price_specs.Params.commit_correct essey_v4_price_specs.Params.commit_spec.ensures
    intro hna
    have hno : essey_v3_market.Market.commit.aborts t_tv0 t_tv1 _admin m clock = .NoAbort := by
      revert hna
      cases essey_v3_market.Market.commit.aborts t_tv0 t_tv1 _admin m clock <;> simp
    obtain ⟨hne, hg, _⟩ := Proofs.ParamsFacts.commit_step t_tv0 t_tv1 _admin m clock hno
    have hn : _root_.MoveOption.is_none essey_v3_market.Market.Params m.val.pending = false := by
      cases hv : m.val.pending.vec with
      | nil => exact absurd hv hne
      | cons a l => simp [_root_.MoveOption.is_none, hv]
    simp [essey_v3_market.Market.pending, hn, bn_ge_decide_le, hg]

end essey_v4_price_specs.Params_Proofs
export essey_v4_price_specs.Params_Proofs (commit_correct)

