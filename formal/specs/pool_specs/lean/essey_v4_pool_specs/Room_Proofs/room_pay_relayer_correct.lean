-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room
import Proofs.RoomGate

-- sui-lean:obligation-fingerprint v1 name=room_pay_relayer_correct sha256=64a704f7e6c0fe705b4a35b33716aac47cb873f78a14d995291634d9459e744b
namespace essey_v4_pool_specs.Room_Proofs

open essey_v4_pool.Pool Proofs.RoomGate

/-- R1 for `room_pay_relayer` (`pool.move:626-631`): it returns only if `W` is on the allow list, and when the pool is
live for it and `W` is not on the list it aborts with 41_008. -/
theorem room_pay_relayer_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (fee : BoundedNat (2^64)) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool) :
    (room_pay_relayer.aborts t_tv0 t_tv1 p _w fee ctx world ga ge = .NoAbort →
      allowed t_tv0 t_tv1 p.val = true) ∧
    (live.aborts t_tv0 p.val = .NoAbort → allowed t_tv0 t_tv1 p.val = false →
      room_pay_relayer.aborts t_tv0 t_tv1 p _w fee ctx world ga ge = .Aborted roomNotAllowed) :=
  ⟨fun h => (room_pay_relayer_noabort t_tv0 t_tv1 h).2.1, fun hl ha => room_pay_relayer_refuses t_tv0 t_tv1 hl ha⟩

/-- R2 for `room_pay_relayer`: a call that returns keeps `reserved_pairs` equal to the sum of the per-room
reservations. -/
theorem room_pay_relayer_keeps_sum (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (fee : BoundedNat (2^64)) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : room_pay_relayer.aborts t_tv0 t_tv1 p _w fee ctx world ga ge = .NoAbort)
    (hinv : resInv t_tv0 p.val) :
    resInv t_tv0 (room_pay_relayer t_tv0 t_tv1 p _w fee ctx world ga ge).1.val :=
  room_pay_relayer_inv t_tv0 t_tv1 h hinv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_pay_relayer_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (_w : t_tv1) (fee : BoundedNat (2^64)) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddress : Address) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists : Bool) : essey_v4_pool_specs.Room.room_pay_relayer_correct t_tv0 t_tv1 p _w fee ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists :=
  by
  unfold essey_v4_pool_specs.Room.room_pay_relayer_correct
  intro hna
  have h : room_pay_relayer.aborts t_tv0 t_tv1 p _w fee ctx world
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists = .NoAbort := by
    revert hna
    cases room_pay_relayer.aborts t_tv0 t_tv1 p _w fee ctx world
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists <;> simp
  obtain ⟨hl, _, hfee, _⟩ := room_pay_relayer_noabort t_tv0 t_tv1 h
  obtain ⟨hval, hbal⟩ := room_pay_relayer_val t_tv0 t_tv1 h
  have ha := (room_pay_relayer_noabort t_tv0 t_tv1 h).2.1
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Room.room_pay_relayer_spec.ensures
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa [relayer_fee] using hfee
  · simp [balance, _root_.Integer.from_u64, _root_.Integer.sub, _root_.Balance.value]
    show (_ : Int) = _
    omega
  · simpa [mode] using live_mode t_tv0 p.val hl
  · rw [hval]
    simp [faucet_balance]
  · rw [hval]
    simp [mode]
  · rw [hval]
    simp [reserved_pairs]
  · exact ha
  · rw [room_allowed_eq]
    unfold allowed
    rw [room_pay_relayer_allow_list t_tv0 t_tv1 h]
    exact ha

end essey_v4_pool_specs.Room_Proofs
export essey_v4_pool_specs.Room_Proofs (room_pay_relayer_correct)

