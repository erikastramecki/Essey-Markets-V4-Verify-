-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room
import Proofs.RoomGate

-- sui-lean:obligation-fingerprint v1 name=room_apply_correct sha256=b8eba595f118d315d60632bac78aefa716e63e37a068fe36d3a6af371170f4fb
namespace essey_v4_pool_specs.Room_Proofs

open essey_v4_pool.Pool Proofs.RoomGate

/-- R1 for `room_apply` (`pool.move:539-555`): it returns only if `W` is on the allow list, and when the pool is live
for it and `W` is not on the list it aborts with 41_008. -/
theorem room_apply_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (root : BoundedNat (2^256)) (nulls leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World) :
    (room_apply.aborts t_tv0 t_tv1 p _w root nulls leaves encs world = .NoAbort →
      allowed t_tv0 t_tv1 p.val = true) ∧
    (live.aborts t_tv0 p.val = .NoAbort → allowed t_tv0 t_tv1 p.val = false →
      room_apply.aborts t_tv0 t_tv1 p _w root nulls leaves encs world = .Aborted roomNotAllowed) :=
  ⟨fun h => (room_apply_noabort t_tv0 t_tv1 h).2.1, fun hl ha => room_apply_refuses t_tv0 t_tv1 hl ha⟩

/-- X1 and R3 (`pool.move:539-555`): a `room_apply` that returns left `reserved_pairs`, every room's reservation
and the allow list as they were; the spent set is the old one plus `nulls[0]` and `nulls[1]`; and it wrote no other
field outside `tree`. The other pool call the V4 loan package makes, `assert_new_business_room`, takes `&Pool`. -/
theorem room_apply_keeps_reservation (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (root : BoundedNat (2^256)) (nulls leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_apply.aborts t_tv0 t_tv1 p _w root nulls leaves encs world = .NoAbort) :
    (room_apply t_tv0 t_tv1 p _w root nulls leaves encs world).1.val.reserved_pairs = p.val.reserved_pairs ∧
    (room_apply t_tv0 t_tv1 p _w root nulls leaves encs world).1.val.room_reserved = p.val.room_reserved ∧
    (room_apply t_tv0 t_tv1 p _w root nulls leaves encs world).1.val.allowed_rooms = p.val.allowed_rooms ∧
    (∀ n, is_spent t_tv0 (room_apply t_tv0 t_tv1 p _w root nulls leaves encs world).1.val n =
      (n == _root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64)) ||
        n == _root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)) || is_spent t_tv0 p.val n)) ∧
    noTree t_tv0 (room_apply t_tv0 t_tv1 p _w root nulls leaves encs world).1.val =
      noTree t_tv0 (spent t_tv0 p.val (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)))
        (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64)))) := by
  have heff := room_apply_effect t_tv0 t_tv1 h
  obtain ⟨hrp, hrr, har⟩ := room_apply_reservation t_tv0 t_tv1 h
  obtain ⟨_, _, _, _, _, _, hgs, _, _⟩ := getters_of_noTree t_tv0 heff
  exact ⟨hrp, hrr, har, fun n => (hgs n).trans (is_spent_spent t_tv0 _ _ _ n), heff⟩

/-- R2 for `room_apply`: a call that returns keeps `reserved_pairs` equal to the sum of the per-room reservations. -/
theorem room_apply_keeps_sum (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (root : BoundedNat (2^256)) (nulls leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_apply.aborts t_tv0 t_tv1 p _w root nulls leaves encs world = .NoAbort)
    (hinv : resInv t_tv0 p.val) :
    resInv t_tv0 (room_apply t_tv0 t_tv1 p _w root nulls leaves encs world).1.val :=
  room_apply_inv t_tv0 t_tv1 h hinv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_apply_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (_w : t_tv1) (root : BoundedNat (2^256)) (nulls : (List (BoundedNat (2^256)))) (leaves : (List (BoundedNat (2^256)))) (encs : (List (List (BoundedNat (2^8))))) (world : World) : essey_v4_pool_specs.Room.room_apply_correct t_tv0 t_tv1 p _w root nulls leaves encs world :=
  by
  unfold essey_v4_pool_specs.Room.room_apply_correct
  intro hna
  have h : room_apply.aborts t_tv0 t_tv1 p _w root nulls leaves encs world = .NoAbort := by
    revert hna
    cases room_apply.aborts t_tv0 t_tv1 p _w root nulls leaves encs world <;> simp
  obtain ⟨hl, _, hn, hlv, hok, _, _, hms, hins⟩ := room_apply_noabort t_tv0 t_tv1 h
  have heff := room_apply_effect t_tv0 t_tv1 h
  obtain ⟨hgb, hgf, hgm, hgv, hgr, hgh, hgs, _, _⟩ := getters_of_noTree t_tv0 heff
  obtain ⟨hne, hu0, hu1⟩ := mark_spent_checked t_tv0 p root _ _ world hms
  have hv := insert_leaves_version t_tv0 _ _ _ _ hins
  rw [mark_spent_val] at hv
  have henc : BoundedNat.eq (_root_.MoveVector.length (List (BoundedNat (2^8))) encs)
      (4 : BoundedNat (2^64)) = true := by
    rw [← (bn_eq_iff_eq _ _).mp (leaves_ok_even leaves encs hok).2]
    exact hlv
  have ha := (room_apply_noabort t_tv0 t_tv1 h).2.1
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Room.room_apply_spec.ensures
  simp only [Bool.and_eq_true, next_index_world, is_known_root_world]
  have hcap := room_apply_capacity t_tv0 t_tv1 h
  obtain ⟨hn0, hn1, hk⟩ := mark_spent_inputs t_tv0 p root _ _ world hms
  have hlen : _root_.MoveVector.length (BoundedNat (2^256)) leaves = (4 : BoundedNat (2^64)) :=
    (bn_eq_iff_eq _ _).mp hlv
  have hl0 := leaves_ok_each leaves encs hok (0 : BoundedNat (2^64)) (by rw [hlen]; decide)
  have hl1 := leaves_ok_each leaves encs hok (1 : BoundedNat (2^64)) (by rw [hlen]; decide)
  have hl2 := leaves_ok_each leaves encs hok (2 : BoundedNat (2^64)) (by rw [hlen]; decide)
  have hl3 := leaves_ok_each leaves encs hok (3 : BoundedNat (2^64)) (by rw [hlen]; decide)
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [hn, hlv, henc]
  · exact hne
  · rw [hu0, hu1]
    rfl
  · simp [hgs, is_spent_spent]
  · simpa [mode] using live_mode t_tv0 p.val hl
  · simpa [version] using hv
  · rw [hgb]
    simp [spent, balance, faucet_balance, mode, reserved_pairs]
  · rw [hgf]
    simp [spent, balance, faucet_balance, mode, reserved_pairs]
  · rw [hgm]
    simp [spent, balance, faucet_balance, mode, reserved_pairs]
  · rw [hgr]
    simp [spent, balance, faucet_balance, mode, reserved_pairs]
  · simp [_root_.Integer.from_u64, _root_.Integer.add, _root_.Integer.mul, _root_.Integer.sub,
      _root_.Integer.lte, reserved_pairs, heartbeat_reserve]
    have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
    have h4 : (4 : BoundedNat (2^64)).val = 4 := rfl
    simp only [h2, h4]
    show (_ : Int) ≤ _
    omega
  · exact hk
  · simp only [hn0, hn1, ↓reduceIte]
  · simp only [hl0.1, hl1.1, hl2.1, hl3.1, ↓reduceIte]
  · simp only [hl0.2, hl1.2, ↓reduceIte]
  · simp only [hl2.2, hl3.2, ↓reduceIte]
  · exact ha
  · rw [room_allowed_eq]
    unfold allowed
    rw [(room_apply_reservation t_tv0 t_tv1 h).2.2]
    exact ha

end essey_v4_pool_specs.Room_Proofs
export essey_v4_pool_specs.Room_Proofs (room_apply_correct)

