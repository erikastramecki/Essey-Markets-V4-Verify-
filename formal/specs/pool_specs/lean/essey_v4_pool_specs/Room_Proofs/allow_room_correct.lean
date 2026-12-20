-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room
import Proofs.RoomGate

-- sui-lean:obligation-fingerprint v1 name=allow_room_correct sha256=e7453344ffca43d6fc2da16542e4cd5e86466892531d9e448bade93f0780a224
namespace essey_v4_pool_specs.Room_Proofs

open essey_v4_pool.Pool Proofs.RoomGate

/-- R1 (`pool.move:232-236`): after `allow_room<T, W>` the witness `W` is on the pool's allow list; the call
wrote no field but `allowed_rooms`; and it keeps the reservation sum. -/
theorem allow_room_effect (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (cap : PoolAdminCap) (p : Mutation (Pool t_tv0)) :
    allowed t_tv0 t_tv1 (allow_room t_tv0 t_tv1 cap p).val = true ∧
    (allow_room t_tv0 t_tv1 cap p).val =
      { p.val with allowed_rooms := (allow_room t_tv0 t_tv1 cap p).val.allowed_rooms } ∧
    (resInv t_tv0 p.val → resInv t_tv0 (allow_room t_tv0 t_tv1 cap p).val) := by
  refine ⟨allow_room_allows t_tv0 t_tv1 cap p, ?_, allow_room_inv t_tv0 t_tv1 cap p⟩
  rw [allow_room_val]
  split <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem allow_room_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (_cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) : essey_v4_pool_specs.Room.allow_room_correct t_tv0 t_tv1 _cap p :=
  by
  unfold essey_v4_pool_specs.Room.allow_room_correct
  intro hna
  have h : allow_room.aborts t_tv0 t_tv1 _cap p = .NoAbort := by
    revert hna
    cases allow_room.aborts t_tv0 t_tv1 _cap p <;> simp
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Room.allow_room_spec.ensures
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [allow_room_val]
    split <;> simp [balance, faucet_balance, mode, reserved_pairs]
  · exact allow_room_allows t_tv0 t_tv1 _cap p

end essey_v4_pool_specs.Room_Proofs
export essey_v4_pool_specs.Room_Proofs (allow_room_correct)

