-- sui-lean:proof-source v1
import essey_v4_pool_specs.Ledger
import Proofs.PoolConserve

-- sui-lean:obligation-fingerprint v1 name=fund_faucet_ledger_correct sha256=8f020b7ff3829a6499353aa2baf768e150787f9d2569396459a80cb3896dd5d2
namespace essey_v4_pool_specs.Ledger_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem fund_faucet_ledger_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (c : (_root_.Coin.Coin t_tv0)) (world : World) : essey_v4_pool_specs.Ledger.fund_faucet_ledger_correct t_tv0 cap p c world :=
  by
  unfold essey_v4_pool_specs.Ledger.fund_faucet_ledger_correct
  intro hna
  have h : essey_v4_pool.Pool.fund_faucet.aborts t_tv0 cap p c world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Ledger.fund_faucet_ledger.aborts
    cases essey_v4_pool.Pool.fund_faucet.aborts t_tv0 cap p c world <;> simp [_root_.Coin.value.aborts]
  obtain ⟨hb, hf⟩ := Proofs.PoolConserve.moved_settles t_tv0 (Proofs.PoolConserve.Moved.fund_faucet cap p c world h)
  dsimp only at hb hf
  have hf' : (essey_v4_pool.Pool.fund_faucet t_tv0 cap p c world).1.val.faucet.value.val =
      p.val.faucet.value.val + c.balance.value.val := by omega
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Ledger.fund_faucet_ledger.ensures
  simp only [essey_v4_pool.Pool.faucet_value_for_spec, essey_v4_pool.Pool.balance_value_for_spec,
    Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp [_root_.Integer.from_u64, _root_.Integer.add, _root_.Balance.value, _root_.Coin.value]
    rw [hf']
    exact Int.natCast_add _ _
  · simp [_root_.Balance.value, BoundedNat.eq]
    omega

end essey_v4_pool_specs.Ledger_Proofs
export essey_v4_pool_specs.Ledger_Proofs (fund_faucet_ledger_correct)

