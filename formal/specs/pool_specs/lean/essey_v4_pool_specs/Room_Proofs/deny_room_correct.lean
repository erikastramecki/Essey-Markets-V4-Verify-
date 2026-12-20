-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room
import Proofs.RoomGate

-- sui-lean:obligation-fingerprint v1 name=deny_room_correct sha256=fb1a6c2e2d56df97d6e05321be195cdc02d47c06ade2fc58951615945fed3abd
namespace essey_v4_pool_specs.Room_Proofs

open essey_v4_pool.Pool Proofs.RoomGate

/-- R6 (`pool.move:240-244`): after `deny_room<T, W>` the witness `W` is not on the pool's allow list, so by the
`_gate` theorems every room entry with `W` aborts; the call wrote no field but `allowed_rooms`; and it keeps the
reservation sum. -/
theorem deny_room_effect (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (cap : PoolAdminCap) (p : Mutation (Pool t_tv0)) :
    allowed t_tv0 t_tv1 (deny_room t_tv0 t_tv1 cap p).val = false ∧
    (deny_room t_tv0 t_tv1 cap p).val =
      { p.val with allowed_rooms := (deny_room t_tv0 t_tv1 cap p).val.allowed_rooms } ∧
    (resInv t_tv0 p.val → resInv t_tv0 (deny_room t_tv0 t_tv1 cap p).val) := by
  refine ⟨deny_room_denies t_tv0 t_tv1 cap p, ?_, deny_room_inv t_tv0 t_tv1 cap p⟩
  rw [deny_room_val]
  split <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem deny_room_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (_cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) : essey_v4_pool_specs.Room.deny_room_correct t_tv0 t_tv1 _cap p :=
  by
  unfold essey_v4_pool_specs.Room.deny_room_correct
  intro hna
  have h : deny_room.aborts t_tv0 t_tv1 _cap p = .NoAbort := by
    revert hna
    cases deny_room.aborts t_tv0 t_tv1 _cap p <;> simp
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Room.deny_room_spec.ensures
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [deny_room_val]
    split <;> simp [balance, faucet_balance, mode, reserved_pairs]
  · simp [room_allowed_eq, deny_room_denies]

end essey_v4_pool_specs.Room_Proofs
export essey_v4_pool_specs.Room_Proofs (deny_room_correct)

