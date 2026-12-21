import essey_v4.Outer
import Proofs.FaultRing
import Proofs.FaultSets
import Proofs.FaultSeal

/-! `outer::prove_fault` (`outer.move:61-71`) as its last line: the stored record, the pinned set its outer layer
names, the two Seal calls, then `fault_inner`. `verify_derived_keys` and `decrypt` are never unfolded here, and the
BLS12-381 natives under them have no equation, so every statement holds whatever those return. `decrypt` hands back
the world it was given (`Proofs.FaultSeal.decrypt_world`; `verify_derived_keys` takes no world), so `fault_inner`
runs on the world `prove_fault` was called with. -/
namespace Proofs.FaultProve

open essey_v4.Outer essey_v4.State_book Proofs.FaultInner Proofs.FaultSets

abbrev Bytes := List (BoundedNat (2^8))

abbrev Point := _root_.Group_ops.Element _root_.Bls12381.G1

/-- The `map_ref!` of `outer.move:65`: one decoded point per derived key, in order. A list longer than `2^64` (no
Move vector is) is read up to its length modulo `2^64`. -/
noncomputable def points (dk : List Bytes) : List Point :=
  (dk.take (_root_.MoveVector.length Bytes dk).val).map _root_.Bls12381.g1_from_bytes

/-- The keys `verify_derived_keys` accepted (`outer.move:64-69`): the decoded points, this package, the leaf's key id
and the responders the caller named in the set the stored outer layer `e` names. -/
noncomputable def verified (e : Layer) (leaf : BoundedNat (2^256)) (ki : List (BoundedNat (2^64)))
    (dk : List Bytes) (w : World) : List _root_.seal_.Bf_hmac_encryption.VerifiedDerivedKey :=
  _root_.seal_.Bf_hmac_encryption.verify_derived_keys (points dk) (package_id w).1 (keeper_key_id leaf w).1
    (responder_keys (pinned_set e) ki (_root_.MoveVector.length Bytes dk))

/-- What `prove_fault` hands to `fault_inner` as `plain` (`outer.move:70`): Seal's `decrypt` of the record's own
outer layer with those keys, under the whole set that layer names. The second component is the world `decrypt`
returns. -/
noncomputable def opened (b : StateBook) (leaf : BoundedNat (2^256)) (ki : List (BoundedNat (2^64)))
    (dk : List Bytes) (w : World) : _root_.MoveOption.MoveOption Bytes × World :=
  _root_.seal_.Bf_hmac_encryption.decrypt (record b leaf w).2.2.1 (verified (record b leaf w).2.2.1 leaf ki dk w)
    (pinned_public_keys (pinned_set (record b leaf w).2.2.1)) w

/-- The loop of `outer.move:65`, value side. -/
theorem points_loop (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256)) (ki : List (BoundedNat (2^64)))
    (e : Layer) (set : BoundedNat (2^8)) (len : BoundedNat (2^64)) (dk : List Bytes) (w : World)
    (hlen : len.val ≤ dk.length) :
    ∀ (n : Nat) (i : BoundedNat (2^64)) (acc : List Point), i.val + n = len.val →
      prove_fault.while_0 i acc book leaf ki h1 e set len dk w =
        prove_fault.while_0.after len
          (acc ++ ((dk.drop i.val).take n).map _root_.Bls12381.g1_from_bytes) book leaf ki h1 e set dk w := by
  have hl := len.property
  intro n
  induction n with
  | zero =>
    intro i acc hi
    rw [prove_fault.while_0.eq_1]
    have hlt : BoundedNat.lt i len = false := nat_blt_eq_false (by omega)
    simp only [hlt, Bool.false_eq_true, if_false, List.take_zero, List.map_nil, List.append_nil]
    rfl
  | succ n ih =>
    intro i acc hi
    rw [prove_fault.while_0.eq_1]
    have hlt : BoundedNat.lt i len = true := nat_blt_eq_true (by omega)
    simp only [hlt, if_true, Prover.Mutation.Mutation.val_ofLocal]
    rw [ih _ _ (by rw [u64_add_one_val i (by omega)]; omega), u64_add_one_val i (by omega),
      drop_take_step dk i.val n (by omega)]
    simp [_root_.MoveVector.push_back, _root_.MoveVector.borrow]

/-- The loop of `outer.move:65`, abort side: it reads below the length and counts below `2^64`, so it aborts nowhere
and hands the same points on. -/
theorem points_aborts_loop (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (ki : List (BoundedNat (2^64))) (e : Layer) (set : BoundedNat (2^8)) (len : BoundedNat (2^64))
    (dk : List Bytes) (w : World) (hlen : len.val ≤ dk.length) :
    ∀ (n : Nat) (i : BoundedNat (2^64)) (acc : List Point), i.val + n = len.val →
      prove_fault.aborts.while_0 i acc book leaf ki h1 e set len dk w =
        prove_fault.aborts.while_0.after len
          (acc ++ ((dk.drop i.val).take n).map _root_.Bls12381.g1_from_bytes) book leaf ki h1 e set dk w := by
  have hl := len.property
  intro n
  induction n with
  | zero =>
    intro i acc hi
    rw [prove_fault.aborts.while_0.eq_1]
    have hlt : BoundedNat.lt i len = false := nat_blt_eq_false (by omega)
    simp only [prove_fault.aborts.while_0_step, hlt, Bool.false_eq_true, if_false, List.take_zero, List.map_nil,
      List.append_nil]
    rfl
  | succ n ih =>
    intro i acc hi
    rw [prove_fault.aborts.while_0.eq_1]
    have hlt : BoundedNat.lt i len = true := nat_blt_eq_true (by omega)
    have hb : _root_.MoveVector.borrow.aborts Bytes dk i = false := by
      simp [_root_.MoveVector.borrow.aborts]
      omega
    have h4 := u64_add_aborts i 1 (by show i.val + 1 < 2^64; omega)
    simp only [prove_fault.aborts.while_0_step, hlt, if_true, hb, h4, Bool.false_eq_true, if_false,
      Prover.Mutation.Mutation.val_ofLocal]
    rw [ih _ _ (by rw [u64_add_one_val i (by omega)]; omega), u64_add_one_val i (by omega),
      drop_take_step dk i.val n (by omega)]
    simp [_root_.MoveVector.push_back, _root_.MoveVector.borrow]

/-- The wrapper. A returning `prove_fault` (`outer.move:61-71`) found the leaf's record, had `responder_keys`,
`verify_derived_keys` and `decrypt` return, and is then exactly `fault_inner` on the record's own `h1` and on what
`decrypt` gave for the record's own outer layer: same abort verdict, same book and world. -/
theorem prove_fault_returns (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (ki : List (BoundedNat (2^64)))
    (dk : List Bytes) (w : World) (h : prove_fault.aborts book leaf ki dk w = .NoAbort) :
    record.aborts book.val leaf w = .NoAbort ∧
      responder_keys.aborts (pinned_set (record book.val leaf w).2.2.1) ki (_root_.MoveVector.length Bytes dk) =
        .NoAbort ∧
      _root_.seal_.Bf_hmac_encryption.verify_derived_keys.aborts (points dk) (package_id w).1
        (keeper_key_id leaf w).1
        (responder_keys (pinned_set (record book.val leaf w).2.2.1) ki (_root_.MoveVector.length Bytes dk)) =
        .NoAbort ∧
      _root_.seal_.Bf_hmac_encryption.decrypt.aborts (record book.val leaf w).2.2.1
        (verified (record book.val leaf w).2.2.1 leaf ki dk w)
        (pinned_public_keys (pinned_set (record book.val leaf w).2.2.1)) w = .NoAbort ∧
      fault_inner.aborts book leaf (record book.val leaf w).2.1 (opened book.val leaf ki dk w).1
        (opened book.val leaf ki dk w).2 = .NoAbort ∧
      prove_fault book leaf ki dk w =
        fault_inner book leaf (record book.val leaf w).2.1 (opened book.val leaf ki dk w).1
          (opened book.val leaf ki dk w).2 := by
  have hlen := _root_.MoveVector.length_val_le dk
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have hal := points_aborts_loop book leaf (record book.val leaf w).2.1 ki (record book.val leaf w).2.2.1
    (pinned_set (record book.val leaf w).2.2.1) (_root_.MoveVector.length Bytes dk) dk w hlen
    (_root_.MoveVector.length Bytes dk).val 0 [] (by rw [h0]; omega)
  have hvl := points_loop book leaf (record book.val leaf w).2.1 ki (record book.val leaf w).2.2.1
    (pinned_set (record book.val leaf w).2.2.1) (_root_.MoveVector.length Bytes dk) dk w hlen
    (_root_.MoveVector.length Bytes dk).val 0 [] (by rw [h0]; omega)
  simp only [h0, List.drop_zero, List.nil_append] at hal hvl
  have hval : prove_fault book leaf ki dk w =
      fault_inner book leaf (record book.val leaf w).2.1 (opened book.val leaf ki dk w).1
        (opened book.val leaf ki dk w).2 := by
    have hv2 : prove_fault book leaf ki dk w =
        prove_fault.while_0 0 [] book leaf ki (record book.val leaf w).2.1 (record book.val leaf w).2.2.1
          (pinned_set (record book.val leaf w).2.2.1) (_root_.MoveVector.length Bytes dk) dk w := rfl
    rw [hv2, hvl]
    rfl
  unfold prove_fault.aborts at h
  cases hr : record.aborts book.val leaf w with
  | Aborted c => simp [hr] at h
  | NoAbort =>
    simp only [hr, pinned_set_aborts] at h
    have h2 : prove_fault.aborts.while_0 0 [] book leaf ki (record book.val leaf w).2.1 (record book.val leaf w).2.2.1
        (pinned_set (record book.val leaf w).2.2.1) (_root_.MoveVector.length Bytes dk) dk w = .NoAbort := h
    rw [hal] at h2
    unfold prove_fault.aborts.while_0.after at h2
    have hk : ∀ w', keeper_key_id.aborts leaf w' = .NoAbort := fun _ => rfl
    cases hp : package_id.aborts w with
    | Aborted c => simp [hp] at h2
    | NoAbort =>
      simp only [hp, hk, pinned_public_keys_aborts] at h2
      split at h2
      · rename_i hrk
        split at h2
        · rename_i hv
          split at h2
          · rename_i hd
            exact ⟨rfl, hrk, hv, hd, h2, hval⟩
          · cases h2
        · cases h2
      · cases h2

/-- `decrypt` (`outer.move:70`) leaves the world as it was. -/
theorem opened_world (b : StateBook) (leaf : BoundedNat (2^256)) (ki : List (BoundedNat (2^64))) (dk : List Bytes)
    (w : World) : (opened b leaf ki dk w).2 = w :=
  Proofs.FaultSeal.decrypt_world _ _ _ _

/-- What a returning `prove_fault` checked (`outer.move:74-75` through the wrapper), at the world it was called with:
the leaf has a record that was not marked, the opened text does not match the stored `h1`, and the book is not
retired. -/
theorem prove_fault_checked (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (ki : List (BoundedNat (2^64)))
    (dk : List Bytes) (w : World) (h : prove_fault.aborts book leaf ki dk w = .NoAbort) :
    Proofs.FaultBook.HasRecord book.val leaf w ∧ (is_faulted book.val leaf w).1 = false ∧
      matches_ (opened book.val leaf ki dk w).1 (record book.val leaf w).2.1 = false ∧
      book.val.retired = false := by
  obtain ⟨_, _, _, _, hfi, _⟩ := prove_fault_returns book leaf ki dk w h
  obtain ⟨hrec, hnf, hm, hr, _⟩ := Proofs.FaultBook.fault_inner_returns book leaf _ _ _ hfi
  rw [opened_world] at hrec hnf
  exact ⟨hrec, hnf, hm, hr⟩

/-- F2, ring, through the wrapper: the fault root read at the call is a known fault root after a returning
`prove_fault`, or it is 0 (`Proofs.FaultRing.fault_inner_old_root`). -/
theorem prove_fault_old_root (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (ki : List (BoundedNat (2^64)))
    (dk : List Bytes) (w : World) (h : prove_fault.aborts book leaf ki dk w = .NoAbort) :
    (fault_root book.val w).1 = 0 ∨
      (is_known_fault_root book.val (fault_root book.val w).1 (prove_fault book leaf ki dk w).2).1 = true := by
  obtain ⟨_, _, _, _, hfi, hval⟩ := prove_fault_returns book leaf ki dk w h
  rw [opened_world] at hfi
  rw [hval, opened_world]
  exact Proofs.FaultRing.fault_inner_old_root book leaf _ _ _ hfi

/-- F1, membership, through the wrapper: after a returning `prove_fault` the fault root is the path root of the
marked leaf over the fault tree the book had at the call (`Proofs.FaultRing.fault_inner_member`). -/
theorem prove_fault_member (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (ki : List (BoundedNat (2^64)))
    (dk : List Bytes) (w : World) (h : prove_fault.aborts book leaf ki dk w = .NoAbort)
    (hring : (Proofs.FaultRing.treeBefore book.val leaf w).roots.length = 30) :
    (fault_root (prove_fault book leaf ki dk w).1.val (prove_fault book leaf ki dk w).2).1 =
      Proofs.FaultRing.pathRoot
        (Proofs.FaultRing.siblings (Proofs.FaultRing.treeBefore book.val leaf w)
          (Proofs.FaultRing.treeBefore book.val leaf w).next_index.val)
        (Proofs.FaultRing.treeBefore book.val leaf w).next_index.val leaf := by
  obtain ⟨_, _, _, _, hfi, hval⟩ := prove_fault_returns book leaf ki dk w h
  rw [opened_world] at hfi
  rw [hval, opened_world]
  exact Proofs.FaultRing.fault_inner_member book leaf _ _ _ hfi hring

/-- F2, frame, through the wrapper: on every object other than the book, the record under any leaf and the fault
tree read after a returning `prove_fault` as at the call (`Proofs.FaultBook.fault_inner_other_object`). -/
theorem prove_fault_other_object (book : Mutation StateBook) (leaf l : BoundedNat (2^256))
    (ki : List (BoundedNat (2^64))) (dk : List Bytes) (w : World) (h : prove_fault.aborts book leaf ki dk w = .NoAbort)
    (u : _root_.Object.UID) (hu : _root_.Dynamic_field.uidKey u ≠ _root_.Dynamic_field.uidKey book.val.id) :
    Proofs.FaultBook.SameOff u l w (prove_fault book leaf ki dk w).2 := by
  obtain ⟨_, _, _, _, hfi, hval⟩ := prove_fault_returns book leaf ki dk w h
  rw [opened_world] at hfi
  rw [hval, opened_world]
  exact Proofs.FaultBook.fault_inner_other_object book leaf _ l _ _ hfi u hu

/-- Step: a returning `prove_fault` keeps the 30-slot fault ring (`Proofs.FaultRing.fault_inner_ring_valid`). -/
theorem prove_fault_ring_valid (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (ki : List (BoundedNat (2^64)))
    (dk : List Bytes) (w : World) (h : prove_fault.aborts book leaf ki dk w = .NoAbort)
    (hv : Proofs.FaultRing.FaultRingValid book.val w) :
    Proofs.FaultRing.FaultRingValid (prove_fault book leaf ki dk w).1.val (prove_fault book leaf ki dk w).2 := by
  obtain ⟨_, _, _, _, hfi, hval⟩ := prove_fault_returns book leaf ki dk w h
  rw [opened_world] at hfi
  rw [hval, opened_world]
  exact Proofs.FaultRing.fault_inner_ring_valid _ _ _ _ _ hfi hv

/-- A returning `prove_fault` from a reachable book state reaches one: it is a returning `fault_inner` on the world
it was called with. -/
theorem prove_fault_reach (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (ki : List (BoundedNat (2^64)))
    (dk : List Bytes) (w : World) (hr : Proofs.FaultRing.FaultReach (book.val, w))
    (h : prove_fault.aborts book leaf ki dk w = .NoAbort) :
    Proofs.FaultRing.FaultReach ((prove_fault book leaf ki dk w).1.val, (prove_fault book leaf ki dk w).2) := by
  obtain ⟨_, _, _, _, hfi, hval⟩ := prove_fault_returns book leaf ki dk w h
  rw [opened_world] at hfi
  rw [hval, opened_world]
  exact Proofs.FaultRing.FaultReach.fault_inner hr hfi

/-- P1-2, F1 membership with `hring` discharged: on a book whose fault ring has 30 slots
(`Proofs.FaultRing.FaultRingValid`), after a returning `prove_fault` the fault root is the path root of the marked
leaf over the fault tree the book had at the call. -/
theorem prove_fault_member_reachable (book : Mutation StateBook) (leaf : BoundedNat (2^256))
    (ki : List (BoundedNat (2^64))) (dk : List Bytes) (w : World) (h : prove_fault.aborts book leaf ki dk w = .NoAbort)
    (hv : Proofs.FaultRing.FaultRingValid book.val w) :
    (fault_root (prove_fault book leaf ki dk w).1.val (prove_fault book leaf ki dk w).2).1 =
      Proofs.FaultRing.pathRoot
        (Proofs.FaultRing.siblings (Proofs.FaultRing.treeBefore book.val leaf w)
          (Proofs.FaultRing.treeBefore book.val leaf w).next_index.val)
        (Proofs.FaultRing.treeBefore book.val leaf w).next_index.val leaf :=
  prove_fault_member book leaf ki dk w h (Proofs.FaultRing.treeBefore_ring book.val leaf w hv)

/-- `prove_fault_member_reachable` for any book state reachable from one with no fault tree. -/
theorem prove_fault_member_of_reach (book : Mutation StateBook) (leaf : BoundedNat (2^256))
    (ki : List (BoundedNat (2^64))) (dk : List Bytes) (w : World) (hr : Proofs.FaultRing.FaultReach (book.val, w))
    (h : prove_fault.aborts book leaf ki dk w = .NoAbort) :
    (fault_root (prove_fault book leaf ki dk w).1.val (prove_fault book leaf ki dk w).2).1 =
      Proofs.FaultRing.pathRoot
        (Proofs.FaultRing.siblings (Proofs.FaultRing.treeBefore book.val leaf w)
          (Proofs.FaultRing.treeBefore book.val leaf w).next_index.val)
        (Proofs.FaultRing.treeBefore book.val leaf w).next_index.val leaf :=
  prove_fault_member_reachable book leaf ki dk w h hr.valid

end Proofs.FaultProve
