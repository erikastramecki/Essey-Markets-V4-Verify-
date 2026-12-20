-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room
import Proofs.RoomGate

-- sui-lean:obligation-fingerprint v1 name=room_reserve_correct sha256=046af8b9d73b69b49807a19ac01611eda0f606acdba7a1283015b4d49828730e
namespace essey_v4_pool_specs.Room_Proofs

open essey_v4_pool.Pool Proofs.RoomGate

/-- R1 for `room_reserve` (`pool.move:608-614`): it returns only if `W` is on the allow list, and when the pool takes
new business and `W` is not on the list it aborts with 41_008. -/
theorem room_reserve_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) (world : World) :
    (room_reserve.aborts t_tv0 t_tv1 p _w room pairs world = .NoAbort →
      allowed t_tv0 t_tv1 p.val = true) ∧
    (live_new.aborts t_tv0 p.val = .NoAbort → allowed t_tv0 t_tv1 p.val = false →
      room_reserve.aborts t_tv0 t_tv1 p _w room pairs world = .Aborted roomNotAllowed) :=
  ⟨fun h => (room_reserve_noabort t_tv0 t_tv1 h).2.1, fun hl ha => room_reserve_refuses t_tv0 t_tv1 hl ha⟩

/-- R2 for `room_reserve`: a call that returns keeps `reserved_pairs` equal to the sum of the per-room reservations. -/
theorem room_reserve_keeps_sum (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) (world : World)
    (h : room_reserve.aborts t_tv0 t_tv1 p _w room pairs world = .NoAbort)
    (hinv : resInv t_tv0 p.val) :
    resInv t_tv0 (room_reserve t_tv0 t_tv1 p _w room pairs world).1.val :=
  room_reserve_inv t_tv0 t_tv1 h hinv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_reserve_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (_w : t_tv1) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) (world : World) : essey_v4_pool_specs.Room.room_reserve_correct t_tv0 t_tv1 p _w room pairs world :=
  by
  unfold essey_v4_pool_specs.Room.room_reserve_correct
  intro hna
  have h : room_reserve.aborts t_tv0 t_tv1 p _w room pairs world = .NoAbort := by
    revert hna
    cases room_reserve.aborts t_tv0 t_tv1 p _w room pairs world <;> simp
  obtain ⟨hln, _, _, _, hcr⟩ := room_reserve_noabort t_tv0 t_tv1 h
  have hval := room_reserve_val t_tv0 t_tv1 h
  obtain ⟨hh, ht⟩ := credit_noabort t_tv0 p room pairs hcr
  have ha := (room_reserve_noabort t_tv0 t_tv1 h).2.1
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Room.room_reserve_spec.ensures
  simp only [Bool.and_eq_true]
  have hcap := room_reserve_capacity t_tv0 t_tv1 h
  rw [room_reserve_world t_tv0 t_tv1 h, hval, next_index_reservation]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa [mode] using live_new_mode t_tv0 p.val hln
  · simp [balance]
  · simp [faucet_balance]
  · simp [mode]
  · simp [reserved_pairs, _root_.Integer.from_u64, _root_.Integer.add, add_val64 _ _ ht]
  · simp [room_reserved_eq, held_credited_same, _root_.Integer.from_u64, _root_.Integer.add, add_val64 _ _ hh]
  · simp [_root_.Integer.from_u64, _root_.Integer.add, _root_.Integer.mul, _root_.Integer.sub,
      _root_.Integer.lte, reserved_pairs, heartbeat_reserve, add_val64 _ _ ht]
    have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
    have h64 : (64 : BoundedNat (2^64)).val = 64 := rfl
    simp only [h2, h64]
    show (_ : Int) ≤ _
    omega
  · exact ha
  · exact ha

end essey_v4_pool_specs.Room_Proofs
export essey_v4_pool_specs.Room_Proofs (room_reserve_correct)

