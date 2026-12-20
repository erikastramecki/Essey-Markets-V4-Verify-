-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=faucet_grant_keeps_spent_correct sha256=f0ff59f67fcb50f56d26d897303b5e528a865d03593759ec3a17b860cbbcad12
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem faucet_grant_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (cap : _root_.essey_v4_pool.Pool.FaucetCap) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (proof : (List (BoundedNat (2^8)))) (note : BoundedNat (2^256)) (fee_note : BoundedNat (2^256)) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (enc_note : (List (BoundedNat (2^8)))) (enc_fee : (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock) (n : BoundedNat (2^256)) (world : World) : essey_v4_pool_specs.Spent_frame.faucet_grant_keeps_spent_correct t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock n world :=
  by
  unfold essey_v4_pool_specs.Spent_frame.faucet_grant_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.faucet_grant.aborts t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct
    fee_commit enc_note enc_fee clock world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.faucet_grant_keeps_spent.aborts
    cases essey_v4_pool.Pool.faucet_grant.aborts t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit
      enc_note enc_fee clock world <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0 (Proofs.PoolSpend.Step.faucet_grant p cap cfg proof note fee_note
    eph_x eph_y fee_ct fee_commit enc_note enc_fee clock world h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.faucet_grant_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (faucet_grant_keeps_spent_correct)

