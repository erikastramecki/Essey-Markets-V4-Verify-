-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=deposit_keeps_spent_correct sha256=45319254dcacf4cf0340797c5cc26fc4abd95eb10ace5398c36726ebdcd95ae7
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem deposit_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (coin : (_root_.Coin.Coin t_tv0)) (proof : (List (BoundedNat (2^8)))) (note : BoundedNat (2^256)) (fee_note : BoundedNat (2^256)) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (enc_note : (List (BoundedNat (2^8)))) (enc_fee : (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock) (ctx : (Mutation _root_.Tx_context.TxContext)) (n : BoundedNat (2^256)) (world : World) : essey_v4_pool_specs.Spent_frame.deposit_keeps_spent_correct t_tv0 p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx n world :=
  by
  unfold essey_v4_pool_specs.Spent_frame.deposit_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.deposit.aborts t_tv0 p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit
    enc_note enc_fee clock ctx world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.deposit_keeps_spent.aborts
    cases essey_v4_pool.Pool.deposit.aborts t_tv0 p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit
      enc_note enc_fee clock ctx world <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0 (Proofs.PoolSpend.Step.deposit p cfg coin proof note fee_note eph_x
    eph_y fee_ct fee_commit enc_note enc_fee clock ctx world h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.deposit_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (deposit_keeps_spent_correct)

