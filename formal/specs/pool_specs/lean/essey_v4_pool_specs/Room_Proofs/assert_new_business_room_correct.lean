-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room
import Proofs.RoomGate

-- sui-lean:obligation-fingerprint v1 name=assert_new_business_room_correct sha256=1b78da888a35ecb82db9fb647bd751394795f1ce45fb0b9ddedd61a363c89b30
namespace essey_v4_pool_specs.Room_Proofs

open essey_v4_pool.Pool Proofs.RoomGate

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem assert_new_business_room_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (_root_.essey_v4_pool.Pool.Pool t_tv0)) (pairs : BoundedNat (2^64)) (world : World) : essey_v4_pool_specs.Room.assert_new_business_room_correct t_tv0 p pairs world :=
  by
  unfold essey_v4_pool_specs.Room.assert_new_business_room_correct
  intro hna
  have h : assert_new_business_room.aborts t_tv0 p pairs world = .NoAbort := by
    revert hna
    cases assert_new_business_room.aborts t_tv0 p pairs world <;> simp
  have hle := assert_room_noabort t_tv0 p pairs world h
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Room.assert_new_business_room_spec.ensures
  rw [assert_room_world]
  simp [_root_.Integer.from_u64, _root_.Integer.add, _root_.Integer.mul, _root_.Integer.lte, reserved_pairs,
    heartbeat_reserve]
  have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
  have h64 : (64 : BoundedNat (2^64)).val = 64 := rfl
  simp only [h2, h64]
  show (_ : Int) ≤ _
  omega

end essey_v4_pool_specs.Room_Proofs
export essey_v4_pool_specs.Room_Proofs (assert_new_business_room_correct)

