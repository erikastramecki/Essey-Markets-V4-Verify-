import essey_v4_pool.Pool

/-! The room gate of `pool.move`: the witness test every room entry makes, what each helper writes, and the
reservation table. Stated over the generated model, because `allowed_rooms` has no getter a Move spec could read. -/
namespace Proofs.RoomGate

open essey_v4_pool.Pool

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]
variable (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]

/-- `W`'s type name is in the pool's allow list: the test `witness` makes (`pool.move:970-972`), and what the
getter `room_allowed<T, W>` returns (`pool.move:715-717`). -/
def allowed (p : Pool t) : Bool :=
  _root_.Vec_set.contains _root_.Type_name.TypeName p.allowed_rooms
    (_root_.Type_name.with_defining_ids (U := _root_.TyCode) w)

/-- Abort 41_008, `E_ROOM_NOT_ALLOWED`. The generator keeps the literal behind this opaque constant. -/
def roomNotAllowed : _root_.Abort.AbortCode := { code := large_uint_u64_41008 }

theorem room_allowed_eq (p : Pool t) : room_allowed t w p = allowed t w p := rfl

theorem witness_aborts (p : Pool t) :
    witness.aborts t w p = if allowed t w p then .NoAbort else .Aborted roomNotAllowed := rfl

/-- The generated abort models chain checks as `match e with | .NoAbort => rest | .Aborted c => .Aborted c`.
If the chain does not abort, neither does `e`, nor the rest. -/
theorem ar_bind {e rest : _root_.Abort.AbortResult _root_.Abort.AbortCode}
    (h : (match e with
      | .NoAbort => rest
      | .Aborted c => .Aborted c) = .NoAbort) : e = .NoAbort ∧ rest = .NoAbort := by
  cases e with
  | NoAbort => exact ⟨rfl, h⟩
  | Aborted c => cases h

/-- An `assert!(c, code)` step: if the chain does not abort, `c` held. -/
theorem ar_if {c : Bool} {rest : _root_.Abort.AbortResult _root_.Abort.AbortCode} {code : _root_.Abort.AbortCode}
    (h : (if c then rest else .Aborted code) = .NoAbort) : c = true ∧ rest = .NoAbort := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => cases h

/-- A native's abort flag: if the chain does not abort, the flag was off. -/
theorem ar_unless {c : Bool} {rest : _root_.Abort.AbortResult _root_.Abort.AbortCode}
    {code : _root_.Abort.AbortCode}
    (h : (if c then .Aborted code else rest) = .NoAbort) : c = false ∧ rest = .NoAbort := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

/-- Every room entry opens with the mode check `l` and then `witness`. If the entry returns, `W` was allowed. -/
theorem gate_noabort {l rest : _root_.Abort.AbortResult _root_.Abort.AbortCode} (p : Pool t)
    (h : (match l with
      | .NoAbort =>
        (match witness.aborts t w p with
          | .NoAbort => rest
          | .Aborted c => .Aborted c)
      | .Aborted c => .Aborted c) = .NoAbort) :
    l = .NoAbort ∧ allowed t w p = true ∧ rest = .NoAbort := by
  obtain ⟨hl, h⟩ := ar_bind h
  obtain ⟨hw, h⟩ := ar_bind h
  rw [witness_aborts] at hw
  cases ha : allowed t w p
  · rw [ha] at hw
    cases hw
  · exact ⟨hl, rfl, h⟩

/-- If the mode check passes and `W` is not allowed, the entry aborts with 41_008 whatever follows. -/
theorem gate_refuses {l rest : _root_.Abort.AbortResult _root_.Abort.AbortCode} (p : Pool t)
    (hl : l = .NoAbort) (ha : allowed t w p = false) :
    (match l with
      | .NoAbort =>
        (match witness.aborts t w p with
          | .NoAbort => rest
          | .Aborted c => .Aborted c)
      | .Aborted c => .Aborted c) = .Aborted roomNotAllowed := by
  subst hl
  simp [witness_aborts, ha]

/-- Every field of the pool but `tree`. -/
def noTree (a : Pool t) :=
  (a.id, a.version, a.nullifiers, a.balance, a.faucet, a.reserved_pairs, a.room_reserved, a.allowed_rooms, a.mode,
    a.fee_cfg, a.relayer_fee, a.pvk_js, a.pvk_dep, a.vk_js_version, a.vk_dep_version, a.vk_js_hash, a.vk_dep_hash,
    a.stub)

theorem active_mut_pool (p : Mutation (Pool t)) (world : World) :
    (active_mut t p world).2.1 = p := by
  unfold active_mut
  split <;> rfl

theorem add_two_val (i n : BoundedNat (2^64)) (hlt : i.val < n.val) (hn : n.val % 2 = 0) (hi : i.val % 2 = 0) :
    (BoundedNat.add i (2 : BoundedNat (2^64))).val = i.val + 2 := by
  have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
  have hb := n.property
  simp only [BoundedNat.add, h2]
  simp only [show (2:Nat)^64 > 0 by decide, dite_true]
  exact Nat.mod_eq_of_lt (by omega)

/-- The insert loop writes `tree` (or the active tree's dynamic field) and nothing else of the pool. -/
theorem insert_loop_frame (x : _) : ∀ (k : Nat) (p : Mutation (Pool t))
    (i : BoundedNat (2^64)) (wd : World) (pid : _root_.Object.ID) (n base : BoundedNat (2^64))
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (w0 : World),
    n.val - i.val ≤ k → n.val % 2 = 0 → i.val % 2 = 0 → noTree t p.val = x →
    noTree t (insert_leaves.while_0 t p i wd pid n base leaves encs w0).1.val = x := by
  intro k
  induction k with
  | zero =>
    intro p i wd pid n base leaves encs w0 hk hn hi hx
    have hlt : BoundedNat.lt i n = false := by
      unfold BoundedNat.lt
      cases h : Nat.blt i.val n.val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [insert_leaves.while_0.eq_1]
    simp [hlt, insert_leaves.while_0.after, hx]
  | succ k ih =>
    intro p i wd pid n base leaves encs w0 hk hn hi hx
    rw [insert_leaves.while_0.eq_1]
    by_cases hlt : BoundedNat.lt i n = true
    · have hiv : i.val < n.val := by
        simpa [BoundedNat.lt] using hlt
      have hadd := add_two_val i n hiv hn hi
      rcases hA : active_mut t p wd with ⟨tm, p2, w3⟩
      have hp2 : p2 = p := by
        have h := active_mut_pool t p wd
        rw [hA] at h
        exact h
      subst hp2
      simp only [hlt, if_true]
      refine ih _ _ _ _ _ _ _ _ _ ?_ hn ?_ ?_
      · rw [hadd]; omega
      · rw [hadd]; omega
      · repeat' split
        all_goals first | exact hx | (rw [← hx]; rfl)
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, insert_leaves.while_0.after, hx]

theorem leaves_ok_even (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
    (h : leaves_ok.aborts leaves encs = .NoAbort) :
    (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val % 2 = 0 ∧
    BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) leaves)
      (_root_.MoveVector.length (List (BoundedNat (2^8))) encs) = true := by
  unfold leaves_ok.aborts at h
  obtain ⟨hlen, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hmod, _⟩ := ar_if h
  refine ⟨?_, hlen⟩
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
  simpa [BoundedNat.eq, BoundedNat.mod, h0, h2] using hmod

/-- The `leaves_ok` loop from position `i`: if it does not abort, every leaf from `i` on passed `in_field` and
every ciphertext passed `enc_ok` (`pool.move:983-987`). -/
theorem leaves_ok_loop (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
    (n : BoundedNat (2^64)) : ∀ (k : Nat) (i : BoundedNat (2^64)), n.val - i.val ≤ k →
    leaves_ok.aborts.while_0 i leaves encs n = .NoAbort →
    ∀ j : BoundedNat (2^64), i.val ≤ j.val → j.val < n.val →
      in_field.aborts (_root_.MoveVector.borrow (BoundedNat (2^256)) leaves j) = .NoAbort ∧
      enc_ok.aborts (_root_.MoveVector.borrow (List (BoundedNat (2^8))) encs j) = .NoAbort := by
  intro k
  induction k with
  | zero =>
    intro i hk _ j hij hjn
    omega
  | succ k ih =>
    intro i hk h j hij hjn
    have hlt : BoundedNat.lt i n = true := by
      simp [BoundedNat.lt]
      omega
    rw [leaves_ok.aborts.while_0.eq_1] at h
    unfold leaves_ok.aborts.while_0_step at h
    simp only [hlt, ↓reduceIte] at h
    cases hb1 : _root_.MoveVector.borrow.aborts (BoundedNat (2^256)) leaves i
    · cases hf : in_field.aborts (_root_.MoveVector.borrow (BoundedNat (2^256)) leaves i) with
      | Aborted c => simp only [hb1, hf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
      | NoAbort =>
        cases hb2 : _root_.MoveVector.borrow.aborts (List (BoundedNat (2^8))) encs i
        · cases he : enc_ok.aborts (_root_.MoveVector.borrow (List (BoundedNat (2^8))) encs i) with
          | Aborted c => simp only [hb1, hf, hb2, he, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
          | NoAbort =>
            cases ha : BoundedNat.add_aborts i (1 : BoundedNat (2^64))
            · simp only [hb1, hf, hb2, he, ha, Bool.false_eq_true, ↓reduceIte] at h
              have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
              have hadd : (BoundedNat.add i (1 : BoundedNat (2^64))).val = i.val + 1 := by
                have hsum := (bn_add_aborts_eq_false_iff _ _).mp ha
                simp only [BoundedNat.add]
                simp only [show (2:Nat)^64 > 0 by decide, dite_true]
                rw [h1] at hsum ⊢
                exact Nat.mod_eq_of_lt hsum
              by_cases hji : j.val = i.val
              · have : j = i := (bn_val_inj _ _).mp hji
                subst this
                exact ⟨hf, he⟩
              · exact ih _ (by rw [hadd]; omega) h j (by rw [hadd]; omega) hjn
            · simp only [hb1, hf, hb2, he, ha, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
        · simp only [hb1, hf, hb2, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    · simp only [hb1, ↓reduceIte, reduceCtorEq] at h

/-- A `leaves_ok` that returns: every leaf is below the field modulus and every ciphertext is 128 bytes. -/
theorem leaves_ok_each (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
    (h : leaves_ok.aborts leaves encs = .NoAbort) (j : BoundedNat (2^64))
    (hj : j.val < (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val) :
    BoundedNat.lt (_root_.MoveVector.borrow (BoundedNat (2^256)) leaves j) _root_.essey_v3_config.Domains.r = true ∧
    BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^8))
      (_root_.MoveVector.borrow (List (BoundedNat (2^8))) encs j)) (128 : BoundedNat (2^64)) = true := by
  unfold leaves_ok.aborts at h
  obtain ⟨_, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_if h
  obtain ⟨hf, he⟩ := leaves_ok_loop leaves encs _ _ (0 : BoundedNat (2^64)) (Nat.le_refl _) h j (Nat.zero_le _) hj
  unfold in_field.aborts at hf
  unfold enc_ok.aborts at he
  exact ⟨(ar_if hf).1, (ar_if he).1⟩

/-- An `insert_leaves` that returns ran on a pool at exactly `VERSION` (`pool.move:1015`). -/
theorem insert_leaves_version (p : Mutation (Pool t)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : insert_leaves.aborts t p leaves encs world = .NoAbort) :
    BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true := by
  cases hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16))
  · exfalso
    revert h
    unfold insert_leaves.aborts
    simp [hv]
  · rfl

/-- `insert_leaves` over an even leaf vector writes `tree` and nothing else of the pool. -/
theorem insert_leaves_frame (p : Mutation (Pool t)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true)
    (hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val % 2 = 0) :
    noTree t (insert_leaves t p leaves encs world).1.val = noTree t p.val := by
  unfold insert_leaves
  simp only [hv, if_true]
  exact insert_loop_frame t _ _ p _ _ _ _ _ _ _ _ (Nat.le_refl _) hn rfl rfl

/-- `mark_spent` adds the two nullifiers and writes nothing else. -/
theorem mark_spent_val (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    (mark_spent t p root n0 n1 world).1.val =
      { p.val with nullifiers := (_root_.Table.add (BoundedNat (2^256)) Bool
          (_root_.Table.add (BoundedNat (2^256)) Bool p.val.nullifiers n0 true) n1 true) } := by
  unfold mark_spent
  rfl

theorem tree_no_world (p : Pool t) (world : World) : (tree_no t p world).2 = world := by
  unfold tree_no
  simp [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]
  split <;> rfl

theorem active_world (p : Pool t) (world : World) : (active t p world).2 = world := by
  unfold active
  have h := tree_no_world t p world
  rcases hT : tree_no t p world with ⟨n, w1⟩
  rw [hT] at h
  simp only at h
  subst h
  simp [_root_.Dynamic_field.borrow]
  split <;> rfl

theorem room_for_world (p : Pool t) (a b : BoundedNat (2^128)) (nb : Bool) (world : World) :
    (room_for t p a b nb world).2 = world := by
  unfold room_for
  have h := active_world t p world
  rcases hT : active t p world with ⟨n, w1⟩
  rw [hT] at h
  exact h

abbrev Rooms := _root_.Table.Table _root_.Object.ID (BoundedNat (2^64))

/-- What `pool::room_reserved(p, room)` returns: the room's entry, or 0 (`pool.move:669-671`). -/
def held (tbl : Rooms) (room : _root_.Object.ID) : BoundedNat (2^64) :=
  if _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl room then
    _root_.Table.borrow _root_.Object.ID (BoundedNat (2^64)) tbl room
  else 0

theorem room_reserved_eq (p : Pool t) (room : _root_.Object.ID) :
    room_reserved t p room = held p.room_reserved room := rfl

/-- The table after `credit_reserved` (`pool.move:1053-1061`). -/
def credited (tbl : Rooms) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) : Rooms :=
  if _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl room then
    _root_.Table.set _root_.Object.ID (BoundedNat (2^64)) tbl room
      (BoundedNat.add (_root_.Table.borrow _root_.Object.ID (BoundedNat (2^64)) tbl room) pairs)
  else _root_.Table.add _root_.Object.ID (BoundedNat (2^64)) tbl room pairs

/-- The table after a `debit_reserved` of a non-zero amount (`pool.move:1063-1068`). -/
def debited (tbl : Rooms) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) : Rooms :=
  _root_.Table.set _root_.Object.ID (BoundedNat (2^64)) tbl room
    (BoundedNat.sub (_root_.Table.borrow _root_.Object.ID (BoundedNat (2^64)) tbl room) pairs)

theorem credit_val (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    (credit_reserved t p room pairs).val =
      { p.val with room_reserved := credited p.val.room_reserved room pairs,
                   reserved_pairs := BoundedNat.add p.val.reserved_pairs pairs } := by
  unfold credit_reserved credited
  cases hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) p.val.room_reserved room <;> rfl

theorem debit_val (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    (debit_reserved t p room pairs).val =
      if BoundedNat.eq pairs (0 : BoundedNat (2^64)) then p.val
      else { p.val with room_reserved := debited p.val.room_reserved room pairs,
                        reserved_pairs := BoundedNat.sub p.val.reserved_pairs pairs } := by
  unfold debit_reserved debited
  cases hc : BoundedNat.eq pairs (0 : BoundedNat (2^64)) <;> rfl

theorem held_credited_same (tbl : Rooms) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    held (credited tbl room pairs) room = BoundedNat.add (held tbl room) pairs := by
  unfold held credited
  cases hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl room
  · simp [table_contains_add_same, table_borrow_add_same_of_not_contains _ _ _ _ _ hc]
  · simp [table_contains_set_same_of_contains _ _ _ _ _ hc, table_borrow_set_same_of_contains _ _ _ _ _ hc]

theorem held_credited_ne (tbl : Rooms) (room r : _root_.Object.ID) (pairs : BoundedNat (2^64)) (h : r ≠ room) :
    held (credited tbl room pairs) r = held tbl r := by
  unfold held credited
  cases hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl room
  · simp [table_contains_add_ne _ _ _ _ _ _ h, table_borrow_add_ne _ _ _ _ _ _ h]
  · simp [TableEffects.contains_set_ne _ _ _ _ _ _ h, TableEffects.borrow_set_ne _ _ _ _ _ _ h]

theorem held_debited_same (tbl : Rooms) (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
    (hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl room = true) :
    held (debited tbl room pairs) room = BoundedNat.sub (held tbl room) pairs := by
  unfold held debited
  simp [hc, table_contains_set_same_of_contains _ _ _ _ _ hc, table_borrow_set_same_of_contains _ _ _ _ _ hc]

theorem held_debited_ne (tbl : Rooms) (room r : _root_.Object.ID) (pairs : BoundedNat (2^64)) (h : r ≠ room) :
    held (debited tbl room pairs) r = held tbl r := by
  unfold held debited
  simp [TableEffects.contains_set_ne _ _ _ _ _ _ h, TableEffects.borrow_set_ne _ _ _ _ _ _ h]

/-- A `credit_reserved` that returns overflowed neither the room's entry nor the total. -/
theorem credit_noabort (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
    (h : credit_reserved.aborts t p room pairs = .NoAbort) :
    (held p.val.room_reserved room).val + pairs.val < 2^64 ∧ p.val.reserved_pairs.val + pairs.val < 2^64 := by
  unfold credit_reserved.aborts at h
  obtain ⟨_, h⟩ := ar_unless h
  cases hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) p.val.room_reserved room
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, h⟩ := ar_unless h
    unfold credit_reserved.aborts.cont_0 at h
    obtain ⟨ht, _⟩ := ar_unless h
    have ht' := (bn_add_aborts_eq_false_iff _ _).mp ht
    have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
    refine ⟨?_, ht'⟩
    simp only [held, hc, Bool.false_eq_true, ↓reduceIte, h0]
    have := pairs.property
    omega
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, h⟩ := ar_unless h
    obtain ⟨hr, h⟩ := ar_unless h
    unfold credit_reserved.aborts.cont_0 at h
    obtain ⟨ht, _⟩ := ar_unless h
    have hr' := (bn_add_aborts_eq_false_iff _ _).mp hr
    have ht' := (bn_add_aborts_eq_false_iff _ _).mp ht
    refine ⟨?_, ht'⟩
    simp only [held, hc, ↓reduceIte]
    exact hr'

/-- A `debit_reserved` of a non-zero amount that returns found the room in the table and underflowed neither
the room's entry nor the total. -/
theorem debit_noabort (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
    (hp : BoundedNat.eq pairs (0 : BoundedNat (2^64)) = false)
    (h : debit_reserved.aborts t p room pairs = .NoAbort) :
    _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) p.val.room_reserved room = true ∧
    pairs.val ≤ (held p.val.room_reserved room).val ∧ pairs.val ≤ p.val.reserved_pairs.val := by
  unfold debit_reserved.aborts at h
  simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
  unfold debit_reserved.aborts.cont_0 at h
  obtain ⟨hb, h⟩ := ar_unless h
  obtain ⟨hr, h⟩ := ar_unless h
  obtain ⟨ht, _⟩ := ar_unless h
  have hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) p.val.room_reserved room = true := by
    simpa [_root_.Table.borrow_mut.aborts, _root_.Table.contains] using hb
  have hr' := (bn_sub_aborts_eq_false_iff_le _ _).mp hr
  have ht' := (bn_sub_aborts_eq_false_iff_le _ _).mp ht
  refine ⟨hc, ?_, ht'⟩
  simp only [held, hc, ↓reduceIte]
  exact hr'

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
/-- Two pools that agree outside `tree` still agree there after the same write to the reservation fields. -/
theorem noTree_reservation {a b : Pool t} (h : noTree t a = noTree t b) (f : Rooms → Rooms)
    (g : BoundedNat (2^64) → BoundedNat (2^64)) :
    noTree t { a with room_reserved := f a.room_reserved, reserved_pairs := g a.reserved_pairs } =
      noTree t { b with room_reserved := f b.room_reserved, reserved_pairs := g b.reserved_pairs } := by
  simp only [noTree, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  rw [h6, h7]
  exact ⟨h1, h2, h3, h4, h5, rfl, rfl, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

/-- The pool with the nullifier table after `mark_spent(p, _, n0, n1)`. -/
def spent (p : Pool t) (n0 n1 : BoundedNat (2^256)) : Pool t :=
  { p with nullifiers := (_root_.Table.add (BoundedNat (2^256)) Bool
      (_root_.Table.add (BoundedNat (2^256)) Bool p.nullifiers n0 true) n1 true) }

theorem live_mode (p : Pool t) (h : live.aborts t p = .NoAbort) :
    BoundedNat.neq p.mode (2 : BoundedNat (2^8)) = true := by
  unfold live.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  exact (ar_if h).1

theorem live_new_mode (p : Pool t) (h : live_new.aborts t p = .NoAbort) :
    BoundedNat.eq p.mode (0 : BoundedNat (2^8)) = true := by
  unfold live_new.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  exact (ar_if h).1

theorem live_of_live_new (p : Pool t) (h : live_new.aborts t p = .NoAbort) : live.aborts t p = .NoAbort := by
  unfold live_new.aborts at h
  exact (ar_bind h).1

/-- A `check_spend` that returns saw two different nullifiers, neither in the table. -/
theorem check_spend_noabort (p : Pool t) (root n0 n1 : BoundedNat (2^256)) (world : World)
    (h : check_spend.aborts t p root n0 n1 world = .NoAbort) :
    BoundedNat.neq n0 n1 = true ∧
    _root_.Table.contains (BoundedNat (2^256)) Bool p.nullifiers n0 = false ∧
    _root_.Table.contains (BoundedNat (2^256)) Bool p.nullifiers n1 = false := by
  unfold check_spend.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_if h
  obtain ⟨hne, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  cases h0 : _root_.Table.contains (BoundedNat (2^256)) Bool p.nullifiers n0
  · simp only [h0, Bool.not_false, ↓reduceIte] at h
    obtain ⟨_, h⟩ := ar_unless h
    unfold check_spend.aborts.cont_0.cont_0.cont_0 at h
    have h1 := (ar_if h).1
    exact ⟨hne, rfl, by simpa using h1⟩
  · simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    unfold check_spend.aborts.cont_0.cont_0.cont_0 at h
    exact absurd (ar_if h).1 (by simp)

theorem known_root_world (p : Pool t) (r : BoundedNat (2^256)) (world : World) :
    (known_root t p r world).2 = world := by
  unfold known_root
  simp [_root_.Dynamic_field.has]
  repeat' split
  all_goals simp [tree_no_world, active_world]

theorem is_known_root_world (p : Pool t) (r : BoundedNat (2^256)) (world : World) :
    (is_known_root t p r world).2 = world := by
  unfold is_known_root
  exact known_root_world t p r world

/-- A `mark_spent` that returns was given two nullifiers below the field modulus and a known root
(`pool.move:998-1001`). -/
theorem mark_spent_inputs (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World)
    (h : mark_spent.aborts t p root n0 n1 world = .NoAbort) :
    BoundedNat.lt n0 _root_.essey_v3_config.Domains.r = true ∧
    BoundedNat.lt n1 _root_.essey_v3_config.Domains.r = true ∧
    (is_known_root t p.val root world).1 = true := by
  unfold mark_spent.aborts at h
  obtain ⟨h, _⟩ := ar_bind h
  unfold check_spend.aborts at h
  obtain ⟨h0, h⟩ := ar_bind h
  obtain ⟨h1, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hk, _⟩ := ar_if h
  unfold in_field.aborts at h0 h1
  exact ⟨(ar_if h0).1, (ar_if h1).1, hk⟩

theorem mark_spent_checked (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World)
    (h : mark_spent.aborts t p root n0 n1 world = .NoAbort) :
    BoundedNat.neq n0 n1 = true ∧ is_spent t p.val n0 = false ∧ is_spent t p.val n1 = false := by
  unfold mark_spent.aborts at h
  exact check_spend_noabort t p.val root n0 n1 world (ar_bind h).1

theorem add_val64 (a b : BoundedNat (2^64)) (h : a.val + b.val < 2^64) :
    (BoundedNat.add a b).val = a.val + b.val := by
  simp only [BoundedNat.add]
  simp only [show (2:Nat)^64 > 0 by decide, dite_true]
  exact Nat.mod_eq_of_lt h

/-- Two pools that agree outside `tree` give the same answer to every getter the room specs read. -/
theorem getters_of_noTree {a b : Pool t} (h : noTree t a = noTree t b) :
    balance t a = balance t b ∧ faucet_balance t a = faucet_balance t b ∧ mode t a = mode t b ∧
    version t a = version t b ∧ reserved_pairs t a = reserved_pairs t b ∧
    (∀ r, room_reserved t a r = room_reserved t b r) ∧ (∀ n, is_spent t a n = is_spent t b n) ∧
    a.allowed_rooms = b.allowed_rooms ∧ a.room_reserved = b.room_reserved := by
  simp only [noTree, Prod.mk.injEq] at h
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := h
  refine ⟨?_, ?_, h9, h2, h6, fun r => ?_, fun n => ?_, h8, h7⟩
  · simp [balance, h4]
  · simp [faucet_balance, h5]
  · simp [room_reserved_eq, h7]
  · simp [is_spent, h3]

/-- R3: after `mark_spent(p, _, n0, n1)` the spent set is the old one plus `n0` and `n1`, nothing more. -/
theorem is_spent_spent (p : Pool t) (n0 n1 n : BoundedNat (2^256)) :
    is_spent t (spent t p n0 n1) n = (n == n1 || n == n0 || is_spent t p n) := by
  simp only [is_spent, spent, table_contains_add]
  cases n == n1 <;> cases n == n0 <;> simp

/-! ## The eight room entries: what a call that returns passed, and what it wrote -/

section entries

variable {p : Mutation (Pool t)} {_w : w} {room : _root_.Object.ID} {root n0 n1 : BoundedNat (2^256)}
  {nulls leaves : List (BoundedNat (2^256))} {encs : List (List (BoundedNat (2^8)))} {world : World}

theorem room_apply_noabort (h : room_apply.aborts t w p _w root nulls leaves encs world = .NoAbort) :
    live.aborts t p.val = .NoAbort ∧ allowed t w p.val = true ∧
    BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) nulls) (2 : BoundedNat (2^64)) = true ∧
    BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) leaves) (4 : BoundedNat (2^64)) = true ∧
    leaves_ok.aborts leaves encs = .NoAbort ∧
    room_for.aborts t p.val ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128) (2 : BoundedNat (2^128))
      false world = .NoAbort ∧
    (room_for t p.val ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128) (2 : BoundedNat (2^128)) false
      world).1 = true ∧
    mark_spent.aborts t p root (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)))
      (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64))) world = .NoAbort ∧
    insert_leaves.aborts t
      (mark_spent t p root (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)))
        (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64))) world).1 leaves encs
      (mark_spent t p root (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)))
        (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64))) world).2 = .NoAbort := by
  unfold room_apply.aborts at h
  obtain ⟨hl, ha, h⟩ := gate_noabort t w p.val h
  obtain ⟨hn, h⟩ := ar_if h
  obtain ⟨hlv, h⟩ := ar_if h
  obtain ⟨hok, h⟩ := ar_bind h
  obtain ⟨hrfa, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hms, h⟩ := ar_bind h
  exact ⟨hl, ha, hn, hlv, hok, hrfa, hroom, hms, h⟩

/-- R3, effect: a `room_apply` that returns added `nulls[0]` and `nulls[1]` to the nullifier table and wrote
nothing else outside `tree`. -/
theorem room_apply_effect (h : room_apply.aborts t w p _w root nulls leaves encs world = .NoAbort) :
    noTree t (room_apply t w p _w root nulls leaves encs world).1.val =
      noTree t (spent t p.val (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)))
        (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64)))) := by
  obtain ⟨_, _, hn, hlv, hok, _, hroom, _, hins⟩ := room_apply_noabort t w h
  have hv := insert_leaves_version t _ _ _ _ hins
  unfold room_apply
  simp only [hn, hlv, hroom, ↓reduceIte, room_for_world]
  rw [insert_leaves_frame t _ _ _ _ hv (leaves_ok_even leaves encs hok).1, mark_spent_val]
  rfl

theorem room_spend_noabort (h : room_spend.aborts t w p _w root n0 n1 leaves encs world = .NoAbort) :
    live.aborts t p.val = .NoAbort ∧ allowed t w p.val = true ∧ leaves_ok.aborts leaves encs = .NoAbort ∧
    (room_for t p.val ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert (BoundedNat.div (_root_.MoveVector.length (BoundedNat (2^256)) leaves)
        (2 : BoundedNat (2^64)))) : BoundedU128) false world).1 = true ∧
    mark_spent.aborts t p root n0 n1 world = .NoAbort ∧
    insert_leaves.aborts t (mark_spent t p root n0 n1 world).1 leaves encs (mark_spent t p root n0 n1 world).2 =
      .NoAbort := by
  unfold room_spend.aborts at h
  obtain ⟨hl, ha, h⟩ := gate_noabort t w p.val h
  obtain ⟨hok, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hms, h⟩ := ar_bind h
  exact ⟨hl, ha, hok, hroom, hms, h⟩

theorem room_spend_effect (h : room_spend.aborts t w p _w root n0 n1 leaves encs world = .NoAbort) :
    noTree t (room_spend t w p _w root n0 n1 leaves encs world).1.val = noTree t (spent t p.val n0 n1) := by
  obtain ⟨_, _, hok, hroom, _, hins⟩ := room_spend_noabort t w h
  have hv := insert_leaves_version t _ _ _ _ hins
  unfold room_spend
  simp only [hroom, ↓reduceIte, room_for_world]
  rw [insert_leaves_frame t _ _ _ _ hv (leaves_ok_even leaves encs hok).1, mark_spent_val]
  rfl

variable {change fee_note : BoundedNat (2^256)} {enc_change enc_fee : List (BoundedNat (2^8))}
  {pairs from_reserved : BoundedNat (2^64)}

theorem room_lock_spend_noabort
    (h : room_lock_spend.aborts t w p _w room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
    live_new.aborts t p.val = .NoAbort ∧ allowed t w p.val = true ∧
    leaves_ok.aborts [change, fee_note] [enc_change, enc_fee] = .NoAbort ∧
    (room_for t p.val (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      (1 : BoundedNat (2^128))) (1 : BoundedNat (2^128)) true world).1 = true ∧
    mark_spent.aborts t p root n0 n1 world = .NoAbort ∧
    insert_leaves.aborts t (mark_spent t p root n0 n1 world).1 [change, fee_note] [enc_change, enc_fee]
      (mark_spent t p root n0 n1 world).2 = .NoAbort ∧
    credit_reserved.aborts t (insert_leaves t (mark_spent t p root n0 n1 world).1 [change, fee_note]
      [enc_change, enc_fee] (mark_spent t p root n0 n1 world).2).1 room (1 : BoundedNat (2^64)) = .NoAbort := by
  unfold room_lock_spend.aborts at h
  obtain ⟨hl, ha, h⟩ := gate_noabort t w p.val h
  obtain ⟨hok, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hms, h⟩ := ar_bind h
  obtain ⟨hins, h⟩ := ar_bind h
  exact ⟨hl, ha, hok, hroom, hms, hins, h⟩

/-- R2 row 1: a `room_lock_spend` that returns spent `n0`, `n1`, credited one pair to `room` and to the total, and
wrote nothing else outside `tree`. -/
theorem room_lock_spend_effect
    (h : room_lock_spend.aborts t w p _w room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
    noTree t (room_lock_spend t w p _w room root n0 n1 change fee_note enc_change enc_fee world).1.val =
      noTree t { spent t p.val n0 n1 with
        room_reserved := credited p.val.room_reserved room (1 : BoundedNat (2^64)),
        reserved_pairs := BoundedNat.add p.val.reserved_pairs (1 : BoundedNat (2^64)) } := by
  obtain ⟨_, _, hok, hroom, _, hins, _⟩ := room_lock_spend_noabort t w h
  have hv := insert_leaves_version t _ _ _ _ hins
  have hX := insert_leaves_frame t (mark_spent t p root n0 n1 world).1 [change, fee_note] [enc_change, enc_fee]
    (mark_spent t p root n0 n1 world).2 hv (leaves_ok_even _ _ hok).1
  rw [mark_spent_val] at hX
  unfold room_lock_spend
  simp only [hroom, ↓reduceIte, room_for_world]
  rw [credit_val]
  exact noTree_reservation t hX (fun r => credited r room (1 : BoundedNat (2^64)))
    (fun x => BoundedNat.add x (1 : BoundedNat (2^64)))

theorem room_insert_noabort
    (h : room_insert.aborts t w p _w room leaves encs from_reserved world = .NoAbort) :
    live.aborts t p.val = .NoAbort ∧ allowed t w p.val = true ∧ leaves_ok.aborts leaves encs = .NoAbort ∧
    BoundedNat.le from_reserved (held p.val.room_reserved room) = true ∧
    BoundedNat.le from_reserved (BoundedNat.div (_root_.MoveVector.length (BoundedNat (2^256)) leaves)
      (2 : BoundedNat (2^64))) = true ∧
    from_reserved.val ≤ p.val.reserved_pairs.val ∧
    (room_for t p.val (BoundedNat.sub ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert from_reserved) : BoundedU128))
      ((BoundedNat.convert (BoundedNat.div (_root_.MoveVector.length (BoundedNat (2^256)) leaves)
        (2 : BoundedNat (2^64)))) : BoundedU128) false world).1 = true ∧
    insert_leaves.aborts t p leaves encs world = .NoAbort ∧
    debit_reserved.aborts t (insert_leaves t p leaves encs world).1 room from_reserved = .NoAbort := by
  unfold room_insert.aborts at h
  obtain ⟨hl, ha, h⟩ := gate_noabort t w p.val h
  obtain ⟨hok, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hboth, h⟩ := ar_if h
  obtain ⟨hsub, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hins, h⟩ := ar_bind h
  have hle := (bn_sub_aborts_eq_false_iff_le _ _).mp hsub
  rw [BoundedNatFacts.convert_val_u64_u128, BoundedNatFacts.convert_val_u64_u128] at hle
  cases hh : BoundedNat.le from_reserved (held p.val.room_reserved room)
  · rw [room_reserved_eq, hh] at hboth
    cases hboth
  · rw [room_reserved_eq, hh] at hboth
    exact ⟨hl, ha, hok, rfl, hboth, hle, hroom, hins, h⟩

/-- R2 row 4: a `room_insert` that returns debited `from_reserved` from `room` and from the total, and wrote
nothing else outside `tree`. -/
theorem room_insert_effect
    (h : room_insert.aborts t w p _w room leaves encs from_reserved world = .NoAbort) :
    noTree t (room_insert t w p _w room leaves encs from_reserved world).1.val =
      noTree t (if BoundedNat.eq from_reserved (0 : BoundedNat (2^64)) then p.val
        else { p.val with
          room_reserved := debited p.val.room_reserved room from_reserved,
          reserved_pairs := BoundedNat.sub p.val.reserved_pairs from_reserved }) := by
  obtain ⟨_, _, hok, hh, hp, _, hroom, hins, _⟩ := room_insert_noabort t w h
  have hv := insert_leaves_version t _ _ _ _ hins
  have hX := insert_leaves_frame t p leaves encs world hv (leaves_ok_even _ _ hok).1
  rw [← room_reserved_eq] at hh
  unfold room_insert
  simp only [hh, hp, hroom, ↓reduceIte, room_for_world]
  rw [debit_val]
  cases h0 : BoundedNat.eq from_reserved (0 : BoundedNat (2^64))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact noTree_reservation t hX (fun r => debited r room from_reserved)
      (fun x => BoundedNat.sub x from_reserved)
  · simp only [↓reduceIte]
    exact hX

theorem room_heartbeat_noabort (h : room_heartbeat.aborts t w p _w room leaves encs world = .NoAbort) :
    live.aborts t p.val = .NoAbort ∧ allowed t w p.val = true ∧ leaves_ok.aborts leaves encs = .NoAbort ∧
    BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) leaves) (2 : BoundedNat (2^64)) = true ∧
    BoundedNat.ge (held p.val.room_reserved room) (1 : BoundedNat (2^64)) = true ∧
    (room_for t p.val ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128) (1 : BoundedNat (2^128)) false
      world).1 = true ∧
    debit_reserved.aborts t p room (1 : BoundedNat (2^64)) = .NoAbort ∧
    insert_leaves.aborts t (debit_reserved t p room (1 : BoundedNat (2^64))) leaves encs world = .NoAbort ∧
    credit_reserved.aborts t (insert_leaves t (debit_reserved t p room (1 : BoundedNat (2^64))) leaves encs
      world).1 room (1 : BoundedNat (2^64)) = .NoAbort := by
  unfold room_heartbeat.aborts at h
  obtain ⟨hl, ha, h⟩ := gate_noabort t w p.val h
  obtain ⟨hok, h⟩ := ar_bind h
  obtain ⟨hlen, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hheld, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hdeb, h⟩ := ar_bind h
  obtain ⟨hins, h⟩ := ar_bind h
  exact ⟨hl, ha, hok, hlen, hheld, hroom, hdeb, hins, h⟩

/-- R2 row 5: a `room_heartbeat` that returns took one pair out of `room` and put one back, and wrote nothing
else outside `tree`. -/
theorem room_heartbeat_effect (h : room_heartbeat.aborts t w p _w room leaves encs world = .NoAbort) :
    noTree t (room_heartbeat t w p _w room leaves encs world).1.val =
      noTree t { p.val with
        room_reserved := credited (debited p.val.room_reserved room (1 : BoundedNat (2^64))) room
          (1 : BoundedNat (2^64)),
        reserved_pairs := BoundedNat.add (BoundedNat.sub p.val.reserved_pairs (1 : BoundedNat (2^64)))
          (1 : BoundedNat (2^64)) } := by
  obtain ⟨_, _, hok, hlen, hheld, hroom, _, hins, _⟩ := room_heartbeat_noabort t w h
  have hv := insert_leaves_version t _ _ _ _ hins
  have hX := insert_leaves_frame t (debit_reserved t p room (1 : BoundedNat (2^64))) leaves encs world hv
    (leaves_ok_even _ _ hok).1
  rw [← room_reserved_eq] at hheld
  unfold room_heartbeat
  simp only [hlen, hheld, hroom, ↓reduceIte, room_for_world]
  rw [credit_val]
  refine (noTree_reservation t hX (fun r => credited r room (1 : BoundedNat (2^64)))
    (fun x => BoundedNat.add x (1 : BoundedNat (2^64)))).trans ?_
  rw [debit_val]
  rfl

theorem room_reserve_noabort (h : room_reserve.aborts t w p _w room pairs world = .NoAbort) :
    live_new.aborts t p.val = .NoAbort ∧ allowed t w p.val = true ∧
    room_for.aborts t p.val (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert pairs) : BoundedU128)) (0 : BoundedNat (2^128)) true world = .NoAbort ∧
    (room_for t p.val (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert pairs) : BoundedU128)) (0 : BoundedNat (2^128)) true world).1 = true ∧
    credit_reserved.aborts t p room pairs = .NoAbort := by
  unfold room_reserve.aborts at h
  obtain ⟨hl, ha, h⟩ := gate_noabort t w p.val h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hrfa, h⟩ := ar_bind h
  obtain ⟨hroom, h⟩ := ar_if h
  exact ⟨hl, ha, hrfa, hroom, h⟩

/-- R2 row 2: a `room_reserve` that returns credited `pairs` to `room` and to the total and wrote nothing else. -/
theorem room_reserve_val (h : room_reserve.aborts t w p _w room pairs world = .NoAbort) :
    (room_reserve t w p _w room pairs world).1.val =
      { p.val with room_reserved := credited p.val.room_reserved room pairs,
                   reserved_pairs := BoundedNat.add p.val.reserved_pairs pairs } := by
  obtain ⟨_, _, _, hroom, _⟩ := room_reserve_noabort t w h
  unfold room_reserve
  simp only [hroom, ↓reduceIte]
  exact credit_val t p room pairs

theorem room_release_noabort (h : room_release.aborts t w p _w room pairs = .NoAbort) :
    live.aborts t p.val = .NoAbort ∧ allowed t w p.val = true ∧
    BoundedNat.ge (held p.val.room_reserved room) pairs = true ∧
    (BoundedNat.eq pairs (0 : BoundedNat (2^64)) = false → debit_reserved.aborts t p room pairs = .NoAbort) := by
  unfold room_release.aborts at h
  obtain ⟨hl, ha, h⟩ := gate_noabort t w p.val h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hheld, h⟩ := ar_if h
  refine ⟨hl, ha, hheld, fun h0 => ?_⟩
  simpa only [h0, Bool.false_eq_true, ↓reduceIte] using h

/-- R2 row 3: a `room_release` that returns debited `pairs` from `room` and from the total and wrote nothing
else. -/
theorem room_release_val (h : room_release.aborts t w p _w room pairs = .NoAbort) :
    (room_release t w p _w room pairs).val =
      if BoundedNat.eq pairs (0 : BoundedNat (2^64)) then p.val
      else { p.val with room_reserved := debited p.val.room_reserved room pairs,
                        reserved_pairs := BoundedNat.sub p.val.reserved_pairs pairs } := by
  obtain ⟨_, _, hheld, _⟩ := room_release_noabort t w h
  rw [← room_reserved_eq] at hheld
  unfold room_release
  simp only [hheld, ↓reduceIte]
  cases h0 : BoundedNat.eq pairs (0 : BoundedNat (2^64))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [debit_val]
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]

variable {fee : BoundedNat (2^64)} {ctx : Mutation _root_.Tx_context.TxContext} {ga : Address} {ge : Bool}

/-- What a `pay` that returns does: `balance` drops by `amount` and no other field is written. -/
theorem pay_val {amount : BoundedNat (2^64)} {to : Address}
    (h : pay.aborts t p amount to ctx world ga ge = .NoAbort) :
    (pay t p amount to ctx world ga ge).1.val =
      { p.val with balance := (pay t p amount to ctx world ga ge).1.val.balance } ∧
    (pay t p amount to ctx world ga ge).1.val.balance.value.val + amount.val = p.val.balance.value.val := by
  cases h0 : BoundedNat.eq amount (0 : BoundedNat (2^64))
  · have hge : BoundedNat.ge (_root_.Balance.value t p.val.balance) amount = true := by
      unfold pay.aborts at h
      simp only [h0, Bool.false_eq_true, ↓reduceIte, _root_.Balance.value.aborts] at h
      exact (ar_if h).1
    have hle : amount.val ≤ p.val.balance.value.val := by
      unfold BoundedNat.ge at hge
      exact nat_le_of_bnot_blt_eq_true hge
    have hge' : BoundedNat.ge p.val.balance.value amount = true := by
      simpa [_root_.Balance.value] using hge
    unfold pay
    simp [h0, hge', _root_.Balance.split, _root_.Balance.value, BoundedNat.sub]
    omega
  · have hz' : amount.val = (0 : BoundedNat (2^64)).val := by
      simpa [BoundedNat.eq] using h0
    have hz : amount.val = 0 := hz'.trans rfl
    unfold pay
    simp [h0, hz]

theorem room_pay_relayer_noabort (h : room_pay_relayer.aborts t w p _w fee ctx world ga ge = .NoAbort) :
    live.aborts t p.val = .NoAbort ∧ allowed t w p.val = true ∧
    BoundedNat.eq fee p.val.relayer_fee = true ∧
    pay.aborts t p fee (_root_.Tx_context.sender ctx.val) ctx world ga ge = .NoAbort := by
  unfold room_pay_relayer.aborts at h
  obtain ⟨hl, ha, h⟩ := gate_noabort t w p.val h
  obtain ⟨hfee, h⟩ := ar_if h
  exact ⟨hl, ha, hfee, h⟩

/-- A `room_pay_relayer` that returns took `fee` out of `balance` and wrote no other field. -/
theorem room_pay_relayer_val (h : room_pay_relayer.aborts t w p _w fee ctx world ga ge = .NoAbort) :
    (room_pay_relayer t w p _w fee ctx world ga ge).1.val =
      { p.val with balance := (room_pay_relayer t w p _w fee ctx world ga ge).1.val.balance } ∧
    (room_pay_relayer t w p _w fee ctx world ga ge).1.val.balance.value.val + fee.val =
      p.val.balance.value.val := by
  obtain ⟨_, _, hfee, hpay⟩ := room_pay_relayer_noabort t w h
  unfold room_pay_relayer
  simp only [hfee, ↓reduceIte]
  exact pay_val t hpay

/-! ## R1: a room entry whose witness is not allowed aborts with 41_008 -/

theorem room_apply_refuses (hl : live.aborts t p.val = .NoAbort) (ha : allowed t w p.val = false) :
    room_apply.aborts t w p _w root nulls leaves encs world = .Aborted roomNotAllowed := by
  unfold room_apply.aborts
  exact gate_refuses t w p.val hl ha

theorem room_spend_refuses (hl : live.aborts t p.val = .NoAbort) (ha : allowed t w p.val = false) :
    room_spend.aborts t w p _w root n0 n1 leaves encs world = .Aborted roomNotAllowed := by
  unfold room_spend.aborts
  exact gate_refuses t w p.val hl ha

theorem room_lock_spend_refuses (hl : live_new.aborts t p.val = .NoAbort) (ha : allowed t w p.val = false) :
    room_lock_spend.aborts t w p _w room root n0 n1 change fee_note enc_change enc_fee world =
      .Aborted roomNotAllowed := by
  unfold room_lock_spend.aborts
  exact gate_refuses t w p.val hl ha

theorem room_insert_refuses (hl : live.aborts t p.val = .NoAbort) (ha : allowed t w p.val = false) :
    room_insert.aborts t w p _w room leaves encs from_reserved world = .Aborted roomNotAllowed := by
  unfold room_insert.aborts
  exact gate_refuses t w p.val hl ha

theorem room_heartbeat_refuses (hl : live.aborts t p.val = .NoAbort) (ha : allowed t w p.val = false) :
    room_heartbeat.aborts t w p _w room leaves encs world = .Aborted roomNotAllowed := by
  unfold room_heartbeat.aborts
  exact gate_refuses t w p.val hl ha

theorem room_reserve_refuses (hl : live_new.aborts t p.val = .NoAbort) (ha : allowed t w p.val = false) :
    room_reserve.aborts t w p _w room pairs world = .Aborted roomNotAllowed := by
  unfold room_reserve.aborts
  exact gate_refuses t w p.val hl ha

theorem room_release_refuses (hl : live.aborts t p.val = .NoAbort) (ha : allowed t w p.val = false) :
    room_release.aborts t w p _w room pairs = .Aborted roomNotAllowed := by
  unfold room_release.aborts
  exact gate_refuses t w p.val hl ha

theorem room_pay_relayer_refuses (hl : live.aborts t p.val = .NoAbort) (ha : allowed t w p.val = false) :
    room_pay_relayer.aborts t w p _w fee ctx world ga ge = .Aborted roomNotAllowed := by
  unfold room_pay_relayer.aborts
  exact gate_refuses t w p.val hl ha

/-- A room that holds something has an entry in the table. -/
theorem held_pos_contains (tbl : Rooms) (r : _root_.Object.ID) (h : 0 < (held tbl r).val) :
    _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl r = true := by
  cases hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl r
  · have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
    simp only [held, hc, Bool.false_eq_true, ↓reduceIte, h0] at h
    omega
  · rfl

theorem sub_add_cancel64 (a b : BoundedNat (2^64)) (h : b.val ≤ a.val) :
    BoundedNat.add (BoundedNat.sub a b) b = a := by
  apply (bn_val_inj _ _).mp
  have ha := a.property
  rw [add_val64 _ _ (by simp only [BoundedNat.sub]; omega)]
  simp only [BoundedNat.sub]
  omega

/-- The credit in `room_lock_spend` overflowed neither the room's entry nor the total. -/
theorem room_lock_spend_bounds
    (h : room_lock_spend.aborts t w p _w room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
    (held p.val.room_reserved room).val + 1 < 2^64 ∧ p.val.reserved_pairs.val + 1 < 2^64 := by
  obtain ⟨_, _, hok, _, _, hins, hcr⟩ := room_lock_spend_noabort t w h
  have hv := insert_leaves_version t _ _ _ _ hins
  have hX := insert_leaves_frame t (mark_spent t p root n0 n1 world).1 [change, fee_note] [enc_change, enc_fee]
    (mark_spent t p root n0 n1 world).2 hv (leaves_ok_even _ _ hok).1
  rw [mark_spent_val] at hX
  obtain ⟨_, _, _, _, hrp, _, _, _, hrr⟩ := getters_of_noTree t hX
  have hb := credit_noabort t _ room (1 : BoundedNat (2^64)) hcr
  rw [hrr] at hb
  have hrp' : (insert_leaves t (mark_spent t p root n0 n1 world).1 [change, fee_note] [enc_change, enc_fee]
      (mark_spent t p root n0 n1 world).2).1.val.reserved_pairs = p.val.reserved_pairs := hrp
  rw [hrp'] at hb
  exact hb

end entries

/-! ## `allow_room` and `deny_room` (R1, R6) -/

section admin

variable (cap : PoolAdminCap) (p : Mutation (Pool t))

/-- `allow_room<T, W>` adds `W`'s name to the allow list unless it is there, and writes no other field. -/
theorem allow_room_val :
    (allow_room t w cap p).val =
      if allowed t w p.val then p.val
      else { p.val with allowed_rooms := (_root_.Vec_set.insert _root_.Type_name.TypeName p.val.allowed_rooms
        (_root_.Type_name.with_defining_ids (U := _root_.TyCode) w)) } := by
  unfold allow_room allowed
  dsimp only
  cases hc : _root_.Vec_set.contains _root_.Type_name.TypeName p.val.allowed_rooms
    (_root_.Type_name.with_defining_ids (U := _root_.TyCode) w) <;> rfl

/-- `deny_room<T, W>` removes `W`'s name from the allow list if it is there, and writes no other field. -/
theorem deny_room_val :
    (deny_room t w cap p).val =
      if allowed t w p.val then
        { p.val with allowed_rooms := (_root_.Vec_set.remove _root_.Type_name.TypeName p.val.allowed_rooms
          (_root_.Type_name.with_defining_ids (U := _root_.TyCode) w)) }
      else p.val := by
  unfold deny_room allowed
  dsimp only
  cases hc : _root_.Vec_set.contains _root_.Type_name.TypeName p.val.allowed_rooms
    (_root_.Type_name.with_defining_ids (U := _root_.TyCode) w) <;> rfl

theorem allow_room_allows : allowed t w (allow_room t w cap p).val = true := by
  rw [allow_room_val]
  cases ha : allowed t w p.val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold allowed
    exact _root_.Vec_set.vec_set_contains_insert_self _ _ _
  · simpa using ha

theorem contains_remove_self (s : _root_.Vec_set.VecSet _root_.Type_name.TypeName)
    (k : _root_.Type_name.TypeName) :
    _root_.Vec_set.contains _root_.Type_name.TypeName (_root_.Vec_set.remove _root_.Type_name.TypeName s k) k =
      false := by
  simp [_root_.Vec_set.contains, _root_.Vec_set.remove]

/-- R6: after `deny_room<T, W>`, `W` is not allowed on that pool. -/
theorem deny_room_denies : allowed t w (deny_room t w cap p).val = false := by
  rw [deny_room_val]
  cases ha : allowed t w p.val
  · simpa using ha
  · simp only [↓reduceIte]
    unfold allowed
    exact contains_remove_self _ _

variable (v : Type) [DecidableEq v] [Inhabited v] [HasCode _root_.TyCode v]

/-- `deny_room<T, W>` leaves every other witness type as it was. -/
theorem deny_room_other
    (hne : _root_.Type_name.with_defining_ids (U := _root_.TyCode) v ≠
      _root_.Type_name.with_defining_ids (U := _root_.TyCode) w) :
    allowed t v (deny_room t w cap p).val = allowed t v p.val := by
  rw [deny_room_val]
  cases ha : allowed t w p.val
  · simp
  · simp only [↓reduceIte]
    unfold allowed
    exact _root_.Vec_set.vec_set_contains_remove_ne _ _ _ _ hne

/-- `allow_room<T, W>` leaves every other witness type as it was. -/
theorem allow_room_other
    (hne : _root_.Type_name.with_defining_ids (U := _root_.TyCode) v ≠
      _root_.Type_name.with_defining_ids (U := _root_.TyCode) w) :
    allowed t v (allow_room t w cap p).val = allowed t v p.val := by
  rw [allow_room_val]
  cases ha : allowed t w p.val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold allowed
    exact _root_.Vec_set.vec_set_contains_insert_ne _ _ _ _ hne
  · simp

end admin

/-! ## Capacity: what `room_for` checks, over the naturals -/

theorem add_val {bound : Nat} (a b : BoundedNat bound) (h : BoundedNat.add_aborts a b = false) :
    (BoundedNat.add a b).val = a.val + b.val := by
  have hlt := (bn_add_aborts_eq_false_iff a b).mp h
  unfold BoundedNat.add
  split
  · exact Nat.mod_eq_of_lt hlt
  · rename_i hb
    exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) hb

theorem mul_val {bound : Nat} (a b : BoundedNat bound) (h : BoundedNat.mul_aborts a b = false) :
    (BoundedNat.mul a b).val = a.val * b.val := by
  have hlt := (bn_mul_aborts_eq_false_iff a b).mp h
  unfold BoundedNat.mul
  split
  · exact Nat.mod_eq_of_lt hlt
  · rename_i hb
    exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) hb

/-- A `room_for` that returns true: the active tree's leaves, two per reserved pair, two per inserted pair and,
for new business, the heartbeat reserve of 64 fit `CAP_LEAVES` (`pool.move:992-996`). -/
theorem room_for_true (p : Pool t) (a b : BoundedNat (2^128)) (nb : Bool) (world : World)
    (ha : room_for.aborts t p a b nb world = .NoAbort) (h : (room_for t p a b nb world).1 = true) :
    (next_index t p world).1.val + 2 * a.val + 2 * b.val + (if nb then 64 else 0) ≤ cap_leaves.val := by
  unfold room_for.aborts at ha
  obtain ⟨_, ha⟩ := ar_bind ha
  unfold room_for at h
  unfold next_index
  rcases hA : active t p world with ⟨tr, w1⟩
  rw [hA] at ha h
  simp only [_root_.essey_v4_pool.Merkle_tree.next_index.aborts] at ha h ⊢
  obtain ⟨hm1, ha⟩ := ar_unless ha
  obtain ⟨hs1, ha⟩ := ar_unless ha
  obtain ⟨hm2, ha⟩ := ar_unless ha
  obtain ⟨hs2, ha⟩ := ar_unless ha
  obtain ⟨hs3, _⟩ := ar_unless ha
  have hle := (bn_le_iff _ _).mp h
  rw [add_val _ _ hs3, add_val _ _ hs2, mul_val _ _ hm2, add_val _ _ hs1, mul_val _ _ hm1,
    BoundedNatFacts.convert_val_u64_u128, BoundedNatFacts.convert_val_u64_u128,
    BoundedNatFacts.convert_val_u64_u128] at hle
  have h2 : (2 : BoundedNat (2^128)).val = 2 := rfl
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h64 : (64 : BoundedNat (2^64)).val = 64 := rfl
  cases nb <;> simp [cap_leaves, h2, h0, h64] at hle ⊢ <;> omega

/-- `assert_new_business_room(p, pairs)` returns only if the active tree's leaves, two per reserved pair, two per
new pair and the heartbeat reserve fit `CAP_LEAVES` (`pool.move:604-606`). -/
theorem assert_room_noabort (p : Pool t) (pairs : BoundedNat (2^64)) (world : World)
    (h : assert_new_business_room.aborts t p pairs world = .NoAbort) :
    (next_index t p world).1.val + 2 * p.reserved_pairs.val + 2 * pairs.val + 64 ≤ cap_leaves.val := by
  unfold assert_new_business_room.aborts at h
  obtain ⟨hrfa, h⟩ := ar_bind h
  obtain ⟨hroom, _⟩ := ar_if h
  have hle := room_for_true t p _ _ true world hrfa hroom
  rw [BoundedNatFacts.convert_val_u64_u128, BoundedNatFacts.convert_val_u64_u128] at hle
  simpa using hle

/-- `assert_new_business_room` takes `&Pool` and returns the world it was given: it writes nothing. -/
theorem assert_room_world (p : Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    assert_new_business_room t p pairs world = world := by
  unfold assert_new_business_room
  simp only [room_for_world]
  split <;> rfl

theorem next_index_world (p : Pool t) (world : World) : (next_index t p world).2 = world := by
  unfold next_index
  exact active_world t p world

/-- `next_index` reads `id` and `tree` only. -/
theorem next_index_reservation (a : Pool t) (rr : Rooms) (rp : BoundedNat (2^64)) (world : World) :
    next_index t { a with room_reserved := rr, reserved_pairs := rp } world = next_index t a world := rfl

section capacity

variable {p : Mutation (Pool t)} {_w : w} {room : _root_.Object.ID} {root n0 n1 : BoundedNat (2^256)}
  {nulls leaves : List (BoundedNat (2^256))} {encs : List (List (BoundedNat (2^8)))} {world : World}
  {change fee_note : BoundedNat (2^256)} {enc_change enc_fee : List (BoundedNat (2^8))}
  {pairs from_reserved : BoundedNat (2^64)}

/-- R3: a `room_apply` that returns had exit room for its four leaves (`pool.move:552`). -/
theorem room_apply_capacity (h : room_apply.aborts t w p _w root nulls leaves encs world = .NoAbort) :
    (next_index t p.val world).1.val + 2 * p.val.reserved_pairs.val + 4 ≤ cap_leaves.val := by
  obtain ⟨_, _, _, _, _, hrfa, hroom, _, _⟩ := room_apply_noabort t w h
  have hle := room_for_true t p.val _ _ false world hrfa hroom
  have h2 : (2 : BoundedNat (2^128)).val = 2 := rfl
  rw [BoundedNatFacts.convert_val_u64_u128, h2] at hle
  simpa using hle

/-- R2: a `room_spend` that returns had exit room for its leaves (`pool.move:531`). -/
theorem room_spend_capacity (h : room_spend.aborts t w p _w root n0 n1 leaves encs world = .NoAbort) :
    (next_index t p.val world).1.val + 2 * p.val.reserved_pairs.val +
      2 * (BoundedNat.div (_root_.MoveVector.length (BoundedNat (2^256)) leaves) (2 : BoundedNat (2^64))).val ≤
      cap_leaves.val := by
  unfold room_spend.aborts at h
  obtain ⟨_, _, h⟩ := gate_noabort t w p.val h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hrfa, h⟩ := ar_bind h
  obtain ⟨hroom, _⟩ := ar_if h
  have hle := room_for_true t p.val _ _ false world hrfa hroom
  rw [BoundedNatFacts.convert_val_u64_u128, BoundedNatFacts.convert_val_u64_u128] at hle
  simpa using hle

/-- R2 row 1: a `room_lock_spend` that returns had new-business room with one more pair reserved
(`pool.move:509-510`). -/
theorem room_lock_spend_capacity
    (h : room_lock_spend.aborts t w p _w room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
    (next_index t p.val world).1.val + 2 * (p.val.reserved_pairs.val + 1) + 2 + 64 ≤ cap_leaves.val := by
  unfold room_lock_spend.aborts at h
  obtain ⟨_, _, h⟩ := gate_noabort t w p.val h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hadd, h⟩ := ar_unless h
  obtain ⟨hrfa, h⟩ := ar_bind h
  obtain ⟨hroom, _⟩ := ar_if h
  have hle := room_for_true t p.val _ _ true world hrfa hroom
  have h1 : (1 : BoundedNat (2^128)).val = 1 := rfl
  rw [add_val _ _ hadd, BoundedNatFacts.convert_val_u64_u128, h1] at hle
  simpa using hle

/-- R2 row 4: a `room_insert` that returns did not take more than the total (`pool.move:575`) and had exit room
with the consumed pairs released (`pool.move:576`). -/
theorem room_insert_capacity
    (h : room_insert.aborts t w p _w room leaves encs from_reserved world = .NoAbort) :
    from_reserved.val ≤ p.val.reserved_pairs.val ∧
    (next_index t p.val world).1.val + 2 * (p.val.reserved_pairs.val - from_reserved.val) +
      2 * (BoundedNat.div (_root_.MoveVector.length (BoundedNat (2^256)) leaves) (2 : BoundedNat (2^64))).val ≤
      cap_leaves.val := by
  obtain ⟨_, _, _, _, _, hrp, _, _, _⟩ := room_insert_noabort t w h
  unfold room_insert.aborts at h
  obtain ⟨_, _, h⟩ := gate_noabort t w p.val h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hrfa, h⟩ := ar_bind h
  obtain ⟨hroom, _⟩ := ar_if h
  have hle := room_for_true t p.val _ _ false world hrfa hroom
  simp only [BoundedNat.sub] at hle
  rw [BoundedNatFacts.convert_val_u64_u128, BoundedNatFacts.convert_val_u64_u128,
    BoundedNatFacts.convert_val_u64_u128] at hle
  exact ⟨hrp, by simpa using hle⟩

/-- R2 row 5: a `room_heartbeat` that returns had exit room for its two leaves (`pool.move:595`). -/
theorem room_heartbeat_capacity (h : room_heartbeat.aborts t w p _w room leaves encs world = .NoAbort) :
    (next_index t p.val world).1.val + 2 * p.val.reserved_pairs.val + 2 ≤ cap_leaves.val := by
  unfold room_heartbeat.aborts at h
  obtain ⟨_, _, h⟩ := gate_noabort t w p.val h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_if h
  obtain ⟨hrfa, h⟩ := ar_bind h
  obtain ⟨hroom, _⟩ := ar_if h
  have hle := room_for_true t p.val _ _ false world hrfa hroom
  have h1 : (1 : BoundedNat (2^128)).val = 1 := rfl
  rw [BoundedNatFacts.convert_val_u64_u128, h1] at hle
  simpa using hle

/-- R2 row 2: a `room_reserve` that returns left new-business room with the new pairs reserved
(`pool.move:611-612`). -/
theorem room_reserve_capacity (h : room_reserve.aborts t w p _w room pairs world = .NoAbort) :
    (next_index t p.val world).1.val + 2 * (p.val.reserved_pairs.val + pairs.val) + 64 ≤ cap_leaves.val := by
  unfold room_reserve.aborts at h
  obtain ⟨_, _, h⟩ := gate_noabort t w p.val h
  obtain ⟨hadd, h⟩ := ar_unless h
  obtain ⟨hrfa, h⟩ := ar_bind h
  obtain ⟨hroom, _⟩ := ar_if h
  have hle := room_for_true t p.val _ _ true world hrfa hroom
  have h0 : (0 : BoundedNat (2^128)).val = 0 := rfl
  rw [add_val _ _ hadd, BoundedNatFacts.convert_val_u64_u128, BoundedNatFacts.convert_val_u64_u128, h0] at hle
  simpa using hle

theorem room_reserve_world (h : room_reserve.aborts t w p _w room pairs world = .NoAbort) :
    (room_reserve t w p _w room pairs world).2 = world := by
  obtain ⟨_, _, _, hroom, _⟩ := room_reserve_noabort t w h
  unfold room_reserve
  simp only [hroom, ↓reduceIte]
  exact room_for_world t _ _ _ _ _

end capacity

/-! ## R2: `reserved_pairs` is the sum of the per-room reservations -/

/-- The pairs reserved across all rooms. -/
def total (tbl : Rooms) : Nat := (tbl.dynamic_fields.map (fun kv => kv.2.val)).sum

/-- No room has two entries in the table. -/
def distinctRooms (tbl : Rooms) : Prop := (tbl.dynamic_fields.map (fun kv => kv.1)).Nodup

/-- I-RES, first clause, over the two fields it reads. -/
def sums (tbl : Rooms) (reserved : BoundedNat (2^64)) : Prop := distinctRooms tbl ∧ reserved.val = total tbl

/-- I-RES, first clause: `reserved_pairs = Σ_room room_reserved[room]`. -/
def resInv (p : Pool t) : Prop := sums p.room_reserved p.reserved_pairs

theorem absent_of_not_contains (tbl : Rooms) (k : _root_.Object.ID)
    (hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl k = false) :
    ∀ kv ∈ tbl.dynamic_fields, kv.1 ≠ k := by
  intro kv hm he
  unfold _root_.Table.contains at hc
  have hnone : tbl.dynamic_fields.find? (fun kv => kv.1 == k) = none := by
    cases hf : tbl.dynamic_fields.find? (fun kv => kv.1 == k)
    · rfl
    · rw [hf] at hc
      cases hc
  have := List.find?_eq_none.mp hnone kv hm
  simp [he] at this

theorem sums_add (tbl : Rooms) (rp : BoundedNat (2^64)) (k : _root_.Object.ID) (v : BoundedNat (2^64))
    (hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl k = false)
    (hinv : sums tbl rp) (h2 : rp.val + v.val < 2^64) :
    sums (_root_.Table.add _root_.Object.ID (BoundedNat (2^64)) tbl k v) (BoundedNat.add rp v) := by
  obtain ⟨hd, hs⟩ := hinv
  have habs := absent_of_not_contains tbl k hc
  refine ⟨?_, ?_⟩
  · unfold distinctRooms _root_.Table.add at *
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨hd, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    obtain ⟨kv, hm, rfl⟩ := List.mem_map.mp ha
    rw [hb]
    exact habs kv hm
  · rw [add_val64 _ _ h2, hs]
    simp [total, _root_.Table.add, List.map_append, List.sum_append]

theorem map_set_absent (l : List (_root_.Object.ID × BoundedNat (2^64))) (k : _root_.Object.ID)
    (v : BoundedNat (2^64)) (h : ∀ kv ∈ l, kv.1 ≠ k) :
    l.map (fun kv => if kv.1 == k then (kv.1, v) else kv) = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hne : (hd.1 == k) = false := by
      have := h hd (List.mem_cons_self ..)
      simpa using this
    simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun kv hm => h kv (List.mem_cons_of_mem _ hm))]

theorem sum_set (l : List (_root_.Object.ID × BoundedNat (2^64))) (k : _root_.Object.ID)
    (v : BoundedNat (2^64)) (hd : (l.map (fun kv => kv.1)).Nodup)
    (kv0 : _root_.Object.ID × BoundedNat (2^64)) (hf : l.find? (fun kv => kv.1 == k) = some kv0) :
    ((l.map (fun kv => if kv.1 == k then (kv.1, v) else kv)).map (fun kv => kv.2.val)).sum + kv0.2.val =
      (l.map (fun kv => kv.2.val)).sum + v.val := by
  induction l with
  | nil => simp at hf
  | cons x tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    cases hk : (x.1 == k)
    · simp only [List.find?_cons, hk] at hf
      have := ih hd.2 hf
      simp only [List.map_cons, hk, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
      omega
    · simp only [List.find?_cons, hk, Option.some.injEq] at hf
      subst hf
      have hxk : x.1 = k := by simpa using hk
      have habs : ∀ kv ∈ tl, kv.1 ≠ k := by
        intro kv hm he
        exact hd.1 (List.mem_map.mpr ⟨kv, hm, he.trans hxk.symm⟩)
      simp only [List.map_cons, hk, ↓reduceIte, List.sum_cons, map_set_absent tl k v habs]
      omega

theorem sums_set (tbl : Rooms) (rp : BoundedNat (2^64)) (k : _root_.Object.ID) (v : BoundedNat (2^64))
    (hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl k = true)
    (hinv : sums tbl rp) :
    distinctRooms (_root_.Table.set _root_.Object.ID (BoundedNat (2^64)) tbl k v) ∧
    total (_root_.Table.set _root_.Object.ID (BoundedNat (2^64)) tbl k v) + (held tbl k).val =
      rp.val + v.val := by
  obtain ⟨hd, hs⟩ := hinv
  unfold _root_.Table.contains at hc
  cases hf : tbl.dynamic_fields.find? (fun kv => kv.1 == k) with
  | none =>
    rw [hf] at hc
    cases hc
  | some kv0 =>
    refine ⟨?_, ?_⟩
    · unfold distinctRooms _root_.Table.set at *
      simp only [List.map_map]
      have hfun : ((fun kv : _root_.Object.ID × BoundedNat (2^64) => kv.1) ∘
          fun kv => if kv.1 == k then (kv.1, v) else kv) = fun kv => kv.1 := by
        funext kv
        simp only [Function.comp]
        split <;> rfl
      rw [hfun]
      exact hd
    · have hb : held tbl k = kv0.2 := by
        simp [held, _root_.Table.contains, _root_.Table.borrow, hf]
      rw [hb, hs]
      exact sum_set tbl.dynamic_fields k v hd kv0 hf

/-- Crediting a room keeps the sum, when neither the entry nor the total overflows. -/
theorem sums_credited (tbl : Rooms) (rp : BoundedNat (2^64)) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (hinv : sums tbl rp)
    (h1 : (held tbl room).val + pairs.val < 2^64) (h2 : rp.val + pairs.val < 2^64) :
    sums (credited tbl room pairs) (BoundedNat.add rp pairs) := by
  cases hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl room
  · simp only [credited, hc, Bool.false_eq_true, ↓reduceIte]
    exact sums_add tbl rp room pairs hc hinv h2
  · obtain ⟨hd, ht⟩ := sums_set tbl rp room
      (BoundedNat.add (_root_.Table.borrow _root_.Object.ID (BoundedNat (2^64)) tbl room) pairs) hc hinv
    have hb : held tbl room = _root_.Table.borrow _root_.Object.ID (BoundedNat (2^64)) tbl room := by
      simp [held, hc]
    simp only [credited, hc, ↓reduceIte]
    refine ⟨hd, ?_⟩
    rw [← hb]
    rw [← hb, add_val64 _ _ h1] at ht
    rw [add_val64 _ _ h2]
    omega

/-- Debiting a room that holds at least `pairs` keeps the sum. -/
theorem sums_debited (tbl : Rooms) (rp : BoundedNat (2^64)) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (hinv : sums tbl rp)
    (hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl room = true)
    (h1 : pairs.val ≤ (held tbl room).val) :
    pairs.val ≤ rp.val ∧ sums (debited tbl room pairs) (BoundedNat.sub rp pairs) := by
  obtain ⟨hd, ht⟩ := sums_set tbl rp room
    (BoundedNat.sub (_root_.Table.borrow _root_.Object.ID (BoundedNat (2^64)) tbl room) pairs) hc hinv
  have hb : held tbl room = _root_.Table.borrow _root_.Object.ID (BoundedNat (2^64)) tbl room := by
    simp [held, hc]
  rw [← hb] at ht
  simp only [BoundedNat.sub] at ht
  refine ⟨by omega, hd, ?_⟩
  simp only [debited, BoundedNat.sub, ← hb]
  omega

/-- With I-RES no room holds more than the total, so the subtractions at `pool.move:575` and `:1067` cannot
underflow once the `held` test has passed. -/
theorem held_le_total (tbl : Rooms) (rp : BoundedNat (2^64)) (room : _root_.Object.ID) (hinv : sums tbl rp) :
    (held tbl room).val ≤ rp.val := by
  cases hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) tbl room
  · have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
    simp only [held, hc, Bool.false_eq_true, ↓reduceIte, h0]
    exact Nat.zero_le _
  · exact (sums_debited tbl rp room (held tbl room) hinv hc (Nat.le_refl _)).1

/-- `resInv` reads `room_reserved` and `reserved_pairs` only. -/
theorem resInv_of_noTree {a b : Pool t} (h : noTree t a = noTree t b) (hb : resInv t b) : resInv t a := by
  obtain ⟨_, _, _, _, hrp, _, _, _, hrr⟩ := getters_of_noTree t h
  have hrp' : a.reserved_pairs = b.reserved_pairs := hrp
  unfold resInv at *
  rw [hrr, hrp']
  exact hb

section invariant

variable {p : Mutation (Pool t)} {_w : w} {room : _root_.Object.ID} {root n0 n1 : BoundedNat (2^256)}
  {nulls leaves : List (BoundedNat (2^256))} {encs : List (List (BoundedNat (2^8)))} {world : World}
  {change fee_note : BoundedNat (2^256)} {enc_change enc_fee : List (BoundedNat (2^8))}
  {pairs from_reserved fee : BoundedNat (2^64)} {ctx : Mutation _root_.Tx_context.TxContext} {ga : Address}
  {ge : Bool}

/-- X1: a `room_apply` that returns left `reserved_pairs`, the whole `room_reserved` table and the allow list as
they were. With `assert_room_world` this covers both pool calls the V4 loan package makes. -/
theorem room_apply_reservation (h : room_apply.aborts t w p _w root nulls leaves encs world = .NoAbort) :
    (room_apply t w p _w root nulls leaves encs world).1.val.reserved_pairs = p.val.reserved_pairs ∧
    (room_apply t w p _w root nulls leaves encs world).1.val.room_reserved = p.val.room_reserved ∧
    (room_apply t w p _w root nulls leaves encs world).1.val.allowed_rooms = p.val.allowed_rooms := by
  obtain ⟨_, _, _, _, hrp, _, _, har, hrr⟩ := getters_of_noTree t (room_apply_effect t w h)
  exact ⟨hrp, hrr, har⟩

/-- R1: the room entries do not write the allow list. `room_apply` is covered by `room_apply_reservation`. -/
theorem room_spend_allow_list (h : room_spend.aborts t w p _w root n0 n1 leaves encs world = .NoAbort) :
    (room_spend t w p _w root n0 n1 leaves encs world).1.val.allowed_rooms = p.val.allowed_rooms :=
  (getters_of_noTree t (room_spend_effect t w h)).2.2.2.2.2.2.2.1

theorem room_lock_spend_allow_list
    (h : room_lock_spend.aborts t w p _w room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
    (room_lock_spend t w p _w room root n0 n1 change fee_note enc_change enc_fee world).1.val.allowed_rooms =
      p.val.allowed_rooms :=
  (getters_of_noTree t (room_lock_spend_effect t w h)).2.2.2.2.2.2.2.1

theorem room_insert_allow_list
    (h : room_insert.aborts t w p _w room leaves encs from_reserved world = .NoAbort) :
    (room_insert t w p _w room leaves encs from_reserved world).1.val.allowed_rooms = p.val.allowed_rooms := by
  rw [(getters_of_noTree t (room_insert_effect t w h)).2.2.2.2.2.2.2.1]
  split <;> rfl

theorem room_heartbeat_allow_list (h : room_heartbeat.aborts t w p _w room leaves encs world = .NoAbort) :
    (room_heartbeat t w p _w room leaves encs world).1.val.allowed_rooms = p.val.allowed_rooms :=
  (getters_of_noTree t (room_heartbeat_effect t w h)).2.2.2.2.2.2.2.1

theorem room_reserve_allow_list (h : room_reserve.aborts t w p _w room pairs world = .NoAbort) :
    (room_reserve t w p _w room pairs world).1.val.allowed_rooms = p.val.allowed_rooms := by
  rw [room_reserve_val t w h]

theorem room_release_allow_list (h : room_release.aborts t w p _w room pairs = .NoAbort) :
    (room_release t w p _w room pairs).val.allowed_rooms = p.val.allowed_rooms := by
  rw [room_release_val t w h]
  split <;> rfl

theorem room_pay_relayer_allow_list (h : room_pay_relayer.aborts t w p _w fee ctx world ga ge = .NoAbort) :
    (room_pay_relayer t w p _w fee ctx world ga ge).1.val.allowed_rooms = p.val.allowed_rooms := by
  rw [(room_pay_relayer_val t w h).1]

theorem room_apply_inv (h : room_apply.aborts t w p _w root nulls leaves encs world = .NoAbort)
    (hinv : resInv t p.val) : resInv t (room_apply t w p _w root nulls leaves encs world).1.val :=
  resInv_of_noTree t (room_apply_effect t w h) hinv

theorem room_spend_inv (h : room_spend.aborts t w p _w root n0 n1 leaves encs world = .NoAbort)
    (hinv : resInv t p.val) : resInv t (room_spend t w p _w root n0 n1 leaves encs world).1.val :=
  resInv_of_noTree t (room_spend_effect t w h) hinv

theorem room_lock_spend_inv
    (h : room_lock_spend.aborts t w p _w room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort)
    (hinv : resInv t p.val) :
    resInv t (room_lock_spend t w p _w room root n0 n1 change fee_note enc_change enc_fee world).1.val := by
  obtain ⟨hh, ht⟩ := room_lock_spend_bounds t w h
  exact resInv_of_noTree t (room_lock_spend_effect t w h)
    (sums_credited p.val.room_reserved p.val.reserved_pairs room (1 : BoundedNat (2^64)) hinv hh ht)

theorem room_reserve_inv (h : room_reserve.aborts t w p _w room pairs world = .NoAbort)
    (hinv : resInv t p.val) : resInv t (room_reserve t w p _w room pairs world).1.val := by
  obtain ⟨_, _, _, _, hcr⟩ := room_reserve_noabort t w h
  obtain ⟨hh, ht⟩ := credit_noabort t p room pairs hcr
  rw [room_reserve_val t w h]
  exact sums_credited p.val.room_reserved p.val.reserved_pairs room pairs hinv hh ht

/-- With I-RES the total never underflows in `room_release`: `held ≥ pairs` is enough (`pool.move:619-621`). -/
theorem room_release_inv (h : room_release.aborts t w p _w room pairs = .NoAbort)
    (hinv : resInv t p.val) : resInv t (room_release t w p _w room pairs).val := by
  obtain ⟨_, _, hheld, _⟩ := room_release_noabort t w h
  have hle : pairs.val ≤ (held p.val.room_reserved room).val := by
    unfold BoundedNat.ge at hheld
    exact nat_le_of_bnot_blt_eq_true hheld
  rw [room_release_val t w h]
  cases h0 : BoundedNat.eq pairs (0 : BoundedNat (2^64))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < (held p.val.room_reserved room).val := by
      have hz : pairs.val ≠ 0 := by
        intro hz
        have h00 : (0 : BoundedNat (2^64)).val = 0 := rfl
        have : BoundedNat.eq pairs (0 : BoundedNat (2^64)) = true := by simp [BoundedNat.eq, hz, h00]
        rw [h0] at this
        cases this
      omega
    exact (sums_debited p.val.room_reserved p.val.reserved_pairs room pairs hinv
      (held_pos_contains _ _ hpos) hle).2
  · simp only [↓reduceIte]
    exact hinv

theorem room_insert_inv (h : room_insert.aborts t w p _w room leaves encs from_reserved world = .NoAbort)
    (hinv : resInv t p.val) :
    resInv t (room_insert t w p _w room leaves encs from_reserved world).1.val := by
  obtain ⟨_, _, _, hheld, _, _, _, _, _⟩ := room_insert_noabort t w h
  have hle : from_reserved.val ≤ (held p.val.room_reserved room).val := (bn_le_iff _ _).mp hheld
  refine resInv_of_noTree t (room_insert_effect t w h) ?_
  cases h0 : BoundedNat.eq from_reserved (0 : BoundedNat (2^64))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < (held p.val.room_reserved room).val := by
      have hz : from_reserved.val ≠ 0 := by
        intro hz
        have h00 : (0 : BoundedNat (2^64)).val = 0 := rfl
        have : BoundedNat.eq from_reserved (0 : BoundedNat (2^64)) = true := by simp [BoundedNat.eq, hz, h00]
        rw [h0] at this
        cases this
      omega
    exact (sums_debited p.val.room_reserved p.val.reserved_pairs room from_reserved hinv
      (held_pos_contains _ _ hpos) hle).2
  · simp only [↓reduceIte]
    exact hinv

theorem room_heartbeat_inv (h : room_heartbeat.aborts t w p _w room leaves encs world = .NoAbort)
    (hinv : resInv t p.val) : resInv t (room_heartbeat t w p _w room leaves encs world).1.val := by
  obtain ⟨_, _, _, _, _, _, hdeb, _, _⟩ := room_heartbeat_noabort t w h
  have h10 : BoundedNat.eq (1 : BoundedNat (2^64)) (0 : BoundedNat (2^64)) = false := rfl
  obtain ⟨hc, hh1, hr1⟩ := debit_noabort t p room (1 : BoundedNat (2^64)) h10 hdeb
  obtain ⟨_, hdebited⟩ := sums_debited p.val.room_reserved p.val.reserved_pairs room (1 : BoundedNat (2^64))
    hinv hc hh1
  refine resInv_of_noTree t (room_heartbeat_effect t w h) ?_
  have hp := p.val.reserved_pairs.property
  have hq := (held p.val.room_reserved room).property
  have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  refine sums_credited _ _ room (1 : BoundedNat (2^64)) hdebited ?_ ?_
  · rw [held_debited_same _ _ _ hc]
    simp only [BoundedNat.sub, h1]
    omega
  · simp only [BoundedNat.sub, h1]
    omega

theorem room_pay_relayer_inv (h : room_pay_relayer.aborts t w p _w fee ctx world ga ge = .NoAbort)
    (hinv : resInv t p.val) : resInv t (room_pay_relayer t w p _w fee ctx world ga ge).1.val := by
  rw [(room_pay_relayer_val t w h).1]
  exact hinv

end invariant

theorem allow_room_inv (cap : PoolAdminCap) (p : Mutation (Pool t)) (hinv : resInv t p.val) :
    resInv t (allow_room t w cap p).val := by
  rw [allow_room_val]
  split <;> exact hinv

theorem deny_room_inv (cap : PoolAdminCap) (p : Mutation (Pool t)) (hinv : resInv t p.val) :
    resInv t (deny_room t w cap p).val := by
  rw [deny_room_val]
  split <;> exact hinv

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
/-- I-RES, base: a pool with no reservation and an empty table, as `create` builds it (`pool.move:213-214`). -/
theorem resInv_base (p : Pool t) (hr : p.reserved_pairs = 0) (ht : p.room_reserved.dynamic_fields = []) :
    resInv t p := by
  unfold resInv sums distinctRooms total
  rw [hr, ht]
  exact ⟨List.nodup_nil, rfl⟩

end Proofs.RoomGate
