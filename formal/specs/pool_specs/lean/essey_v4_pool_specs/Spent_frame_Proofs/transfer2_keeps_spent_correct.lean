-- sui-lean:proof-source v1
import essey_v4_pool_specs.Spent_frame
import Proofs.PoolSpend

-- sui-lean:obligation-fingerprint v1 name=transfer2_keeps_spent_correct sha256=1233cc47d3176df1d50899abcf246d3bc6d53264161ba2caa7f748e83154e61b
namespace essey_v4_pool_specs.Spent_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem transfer2_keeps_spent_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (proof : (List (BoundedNat (2^8)))) (root : BoundedNat (2^256)) (n0 : BoundedNat (2^256)) (n1 : BoundedNat (2^256)) (outs : (List (BoundedNat (2^256)))) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : (List (List (BoundedNat (2^8))))) (now_s : BoundedNat (2^64)) (cap_ct : (List (BoundedNat (2^256)))) (clock : _root_.Clock.Clock) (ctx : (Mutation _root_.Tx_context.TxContext)) (n : BoundedNat (2^256)) (world : World) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddress : Address) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists : Bool) : essey_v4_pool_specs.Spent_frame.transfer2_keeps_spent_correct t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock ctx n world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists :=
  by
  unfold essey_v4_pool_specs.Spent_frame.transfer2_keeps_spent_correct
  intro hna
  have h : essey_v4_pool.Pool.transfer2.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
    relayer relayer_fee encs now_s cap_ct clock ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
    __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Spent_frame.transfer2_keeps_spent.aborts
    cases essey_v4_pool.Pool.transfer2.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
      relayer relayer_fee encs now_s cap_ct clock ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists <;> simp
  have hk := Proofs.PoolSpend.step_kept t_tv0 (Proofs.PoolSpend.Step.transfer2 p cfg proof root n0 n1 outs eph_x
    eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock ctx world
    __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists
    h) n
  unfold Proofs.PoolSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Spent_frame.transfer2_keeps_spent.ensures
  simp only [essey_v4_pool.Pool.is_spent_for_spec]
  cases hs : _root_.Table.contains (BoundedNat (2^256)) Bool p.val.nullifiers n
  · simp
  · simpa using hk hs

end essey_v4_pool_specs.Spent_frame_Proofs
export essey_v4_pool_specs.Spent_frame_Proofs (transfer2_keeps_spent_correct)

