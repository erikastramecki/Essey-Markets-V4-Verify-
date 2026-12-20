-- sui-lean:proof-source v1
import essey_v4_pool_specs.Ledger
import Proofs.PoolConserve

-- sui-lean:obligation-fingerprint v1 name=room_pay_relayer_ledger_correct sha256=4f93659a399b86edc625d2276fcaa802db4b8b8182c9626171cdb072f7fc0aeb
namespace essey_v4_pool_specs.Ledger_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_pay_relayer_ledger_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (w : t_tv1) (fee : BoundedNat (2^64)) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddress : Address) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists : Bool) : essey_v4_pool_specs.Ledger.room_pay_relayer_ledger_correct t_tv0 t_tv1 p w fee ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists :=
  by
  unfold essey_v4_pool_specs.Ledger.room_pay_relayer_ledger_correct
  intro hna
  have h : essey_v4_pool.Pool.room_pay_relayer.aborts t_tv0 t_tv1 p w fee ctx world
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Ledger.room_pay_relayer_ledger.aborts
    cases essey_v4_pool.Pool.room_pay_relayer.aborts t_tv0 t_tv1 p w fee ctx world
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists <;> simp
  obtain ⟨hb, hf⟩ := Proofs.PoolConserve.moved_settles t_tv0 (Proofs.PoolConserve.Moved.room_pay_relayer t_tv1 p w
    fee ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
    __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists h)
  dsimp only at hb hf
  have hle : fee.val ≤ p.val.balance.value.val := by omega
  have hb' : (essey_v4_pool.Pool.room_pay_relayer t_tv0 t_tv1 p w fee ctx world
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists).1.val.balance.value.val =
      p.val.balance.value.val - fee.val := by omega
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Ledger.room_pay_relayer_ledger.ensures
  simp only [essey_v4_pool.Pool.faucet_value_for_spec, essey_v4_pool.Pool.balance_value_for_spec,
    Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp [_root_.Integer.from_u64, _root_.Integer.sub, _root_.Balance.value]
    rw [hb']
    exact Int.ofNat_sub hle
  · simp [_root_.Balance.value, BoundedNat.eq]
    omega

end essey_v4_pool_specs.Ledger_Proofs
export essey_v4_pool_specs.Ledger_Proofs (room_pay_relayer_ledger_correct)

