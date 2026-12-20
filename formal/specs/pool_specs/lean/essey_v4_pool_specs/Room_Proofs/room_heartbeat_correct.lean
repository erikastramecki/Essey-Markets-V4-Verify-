-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room
import Proofs.RoomGate

-- sui-lean:obligation-fingerprint v1 name=room_heartbeat_correct sha256=93e43f6834292a9c20661eced813d57a9b9783630681a7f33d2ea2eb338f412a
namespace essey_v4_pool_specs.Room_Proofs

open essey_v4_pool.Pool Proofs.RoomGate

/-- R1 for `room_heartbeat` (`pool.move:583-599`): it returns only if `W` is on the allow list, and when the pool is
live for it and `W` is not on the list it aborts with 41_008. -/
theorem room_heartbeat_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (room : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
    (world : World) :
    (room_heartbeat.aborts t_tv0 t_tv1 p _w room leaves encs world = .NoAbort →
      allowed t_tv0 t_tv1 p.val = true) ∧
    (live.aborts t_tv0 p.val = .NoAbort → allowed t_tv0 t_tv1 p.val = false →
      room_heartbeat.aborts t_tv0 t_tv1 p _w room leaves encs world = .Aborted roomNotAllowed) :=
  ⟨fun h => (room_heartbeat_noabort t_tv0 t_tv1 h).2.1, fun hl ha => room_heartbeat_refuses t_tv0 t_tv1 hl ha⟩

/-- R2 for `room_heartbeat`: a call that returns keeps `reserved_pairs` equal to the sum of the per-room reservations.
-/
theorem room_heartbeat_keeps_sum (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (room : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
    (world : World)
    (h : room_heartbeat.aborts t_tv0 t_tv1 p _w room leaves encs world = .NoAbort)
    (hinv : resInv t_tv0 p.val) :
    resInv t_tv0 (room_heartbeat t_tv0 t_tv1 p _w room leaves encs world).1.val :=
  room_heartbeat_inv t_tv0 t_tv1 h hinv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_heartbeat_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (_w : t_tv1) (room : _root_.Object.ID) (leaves : (List (BoundedNat (2^256)))) (encs : (List (List (BoundedNat (2^8))))) (world : World) : essey_v4_pool_specs.Room.room_heartbeat_correct t_tv0 t_tv1 p _w room leaves encs world :=
  by
  unfold essey_v4_pool_specs.Room.room_heartbeat_correct
  intro hna
  have h : room_heartbeat.aborts t_tv0 t_tv1 p _w room leaves encs world = .NoAbort := by
    revert hna
    cases room_heartbeat.aborts t_tv0 t_tv1 p _w room leaves encs world <;> simp
  obtain ⟨hl, _, _, hlen, hheld, _, hdeb, hins, _⟩ := room_heartbeat_noabort t_tv0 t_tv1 h
  have heff := room_heartbeat_effect t_tv0 t_tv1 h
  obtain ⟨hgb, hgf, hgm, hgv, hgr, hgh, hgs, _, _⟩ := getters_of_noTree t_tv0 heff
  have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have h10 : BoundedNat.eq (1 : BoundedNat (2^64)) (0 : BoundedNat (2^64)) = false := rfl
  obtain ⟨hc, hh1, hr1⟩ := debit_noabort t_tv0 p room (1 : BoundedNat (2^64)) h10 hdeb
  have hv' := insert_leaves_version t_tv0 _ _ _ _ hins
  rw [debit_val] at hv'
  have hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true := hv'
  have ha := (room_heartbeat_noabort t_tv0 t_tv1 h).2.1
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Room.room_heartbeat_spec.ensures
  simp only [Bool.and_eq_true, next_index_world]
  have hcap := room_heartbeat_capacity t_tv0 t_tv1 h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact hlen
  · simpa [room_reserved_eq] using hheld
  · simpa [mode] using live_mode t_tv0 p.val hl
  · simpa [version] using hv
  · rw [hgb]
    simp [balance]
  · rw [hgf]
    simp [faucet_balance]
  · rw [hgm]
    simp [mode]
  · rw [hgr]
    simp [reserved_pairs, sub_add_cancel64 _ _ hr1]
  · rw [hgh]
    simp [room_reserved_eq, held_credited_same, held_debited_same _ _ _ hc, sub_add_cancel64 _ _ hh1]
  · simp [_root_.Integer.from_u64, _root_.Integer.add, _root_.Integer.mul, _root_.Integer.sub,
      _root_.Integer.lte, reserved_pairs, heartbeat_reserve]
    have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
    simp only [h2]
    show (_ : Int) ≤ _
    omega
  · exact ha
  · rw [room_allowed_eq]
    unfold allowed
    rw [room_heartbeat_allow_list t_tv0 t_tv1 h]
    exact ha

end essey_v4_pool_specs.Room_Proofs
export essey_v4_pool_specs.Room_Proofs (room_heartbeat_correct)

