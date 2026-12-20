-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room
import Proofs.RoomGate

-- sui-lean:obligation-fingerprint v1 name=room_lock_spend_correct sha256=f7885c27a147eaa958da25d29c12d044dfbaf7dd8e72df9856fe7ac2e19b8a6a
namespace essey_v4_pool_specs.Room_Proofs

open essey_v4_pool.Pool Proofs.RoomGate

/-- R1 for `room_lock_spend` (`pool.move:492-514`): it returns only if `W` is on the allow list, and when the pool
takes new business and `W` is not on the list it aborts with 41_008. -/
theorem room_lock_spend_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (room : _root_.Object.ID) (root n0 n1 change fee_note : BoundedNat (2^256))
    (enc_change enc_fee : List (BoundedNat (2^8))) (world : World) :
    (room_lock_spend.aborts t_tv0 t_tv1 p _w room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort →
      allowed t_tv0 t_tv1 p.val = true) ∧
    (live_new.aborts t_tv0 p.val = .NoAbort → allowed t_tv0 t_tv1 p.val = false →
      room_lock_spend.aborts t_tv0 t_tv1 p _w room root n0 n1 change fee_note enc_change enc_fee world =
        .Aborted roomNotAllowed) :=
  ⟨fun h => (room_lock_spend_noabort t_tv0 t_tv1 h).2.1, fun hl ha => room_lock_spend_refuses t_tv0 t_tv1 hl ha⟩

/-- R2 for `room_lock_spend`: a call that returns keeps `reserved_pairs` equal to the sum of the per-room
reservations. -/
theorem room_lock_spend_keeps_sum (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (room : _root_.Object.ID) (root n0 n1 change fee_note : BoundedNat (2^256))
    (enc_change enc_fee : List (BoundedNat (2^8))) (world : World)
    (h : room_lock_spend.aborts t_tv0 t_tv1 p _w room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort)
    (hinv : resInv t_tv0 p.val) :
    resInv t_tv0 (room_lock_spend t_tv0 t_tv1 p _w room root n0 n1 change fee_note enc_change enc_fee world).1.val :=
  room_lock_spend_inv t_tv0 t_tv1 h hinv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_lock_spend_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (_w : t_tv1) (room : _root_.Object.ID) (root : BoundedNat (2^256)) (n0 : BoundedNat (2^256)) (n1 : BoundedNat (2^256)) (change : BoundedNat (2^256)) (fee_note : BoundedNat (2^256)) (enc_change : (List (BoundedNat (2^8)))) (enc_fee : (List (BoundedNat (2^8)))) (world : World) : essey_v4_pool_specs.Room.room_lock_spend_correct t_tv0 t_tv1 p _w room root n0 n1 change fee_note enc_change enc_fee world :=
  by
  unfold essey_v4_pool_specs.Room.room_lock_spend_correct
  intro hna
  have h : room_lock_spend.aborts t_tv0 t_tv1 p _w room root n0 n1 change fee_note enc_change
      enc_fee world = .NoAbort := by
    revert hna
    cases room_lock_spend.aborts t_tv0 t_tv1 p _w room root n0 n1 change fee_note enc_change enc_fee world <;> simp
  obtain ⟨hln, _, _, _, hms, hins, _⟩ := room_lock_spend_noabort t_tv0 t_tv1 h
  have heff := room_lock_spend_effect t_tv0 t_tv1 h
  obtain ⟨hgb, hgf, hgm, hgv, hgr, hgh, hgs, _, _⟩ := getters_of_noTree t_tv0 heff
  obtain ⟨hne, hu0, hu1⟩ := mark_spent_checked t_tv0 p root n0 n1 world hms
  obtain ⟨hh, ht⟩ := room_lock_spend_bounds t_tv0 t_tv1 h
  have hv := insert_leaves_version t_tv0 _ _ _ _ hins
  rw [mark_spent_val] at hv
  have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have ha := (room_lock_spend_noabort t_tv0 t_tv1 h).2.1
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Room.room_lock_spend_spec.ensures
  simp only [Bool.and_eq_true, next_index_world]
  have hcap := room_lock_spend_capacity t_tv0 t_tv1 h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hgs n0, hgs n1]
    simp [is_spent, spent, table_contains_add]
  · simp [hu0, hu1]
  · exact hne
  · simpa [mode] using live_new_mode t_tv0 p.val hln
  · simpa [version] using hv
  · rw [hgb]
    simp [spent, balance, faucet_balance, mode, reserved_pairs]
  · rw [hgf]
    simp [spent, balance, faucet_balance, mode, reserved_pairs]
  · rw [hgm]
    simp [spent, balance, faucet_balance, mode, reserved_pairs]
  · rw [hgr]
    simp [reserved_pairs, _root_.Integer.from_u64, _root_.Integer.add, add_val64 p.val.reserved_pairs 1 ht, h1]
  · rw [hgh]
    simp [room_reserved_eq, held_credited_same, _root_.Integer.from_u64, _root_.Integer.add,
      add_val64 (held p.val.room_reserved room) 1 hh, h1]
  · simp [_root_.Integer.from_u64, _root_.Integer.add, _root_.Integer.mul, _root_.Integer.sub,
      _root_.Integer.lte, reserved_pairs, heartbeat_reserve]
    have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
    have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
    have h64 : (64 : BoundedNat (2^64)).val = 64 := rfl
    simp only [h2, h1, h64]
    show (_ : Int) ≤ _
    omega
  · exact ha
  · rw [room_allowed_eq]
    unfold allowed
    rw [room_lock_spend_allow_list t_tv0 t_tv1 h]
    exact ha

end essey_v4_pool_specs.Room_Proofs
export essey_v4_pool_specs.Room_Proofs (room_lock_spend_correct)

