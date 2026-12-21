import essey_v4.Action
import Proofs.BookSpend

/-! `action::act` (L2.31, R4, X2) over the generated model: what a call that returns has checked and written.
The pool lemmas of the first section restate, for this package's copy of the pool model, facts proven in
`formal/specs/pool_specs/lean/Proofs` (a spec package cannot import another package's proofs). -/
namespace Proofs.LoanAct

open essey_v4.Action essey_v4_pool.Pool Proofs.BookSpend

section Pool

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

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

theorem known_root_world (p : Pool t) (r : BoundedNat (2^256)) (world : World) :
    (known_root t p r world).2 = world := by
  unfold known_root
  simp [_root_.Dynamic_field.has]
  repeat' split
  all_goals simp [tree_no_world, active_world]

theorem check_spend_world (p : Pool t) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    check_spend t p root n0 n1 world = world := by
  unfold check_spend
  simp [known_root_world]

theorem assert_new_business_room_world (p : Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    assert_new_business_room t p pairs world = world := by
  unfold assert_new_business_room
  simp [room_for_world]

theorem active_mut_pool (p : Mutation (Pool t)) (world : World) : (active_mut t p world).2.1 = p := by
  unfold active_mut
  simp

theorem active_mut_world (p : Mutation (Pool t)) (world : World) : (active_mut t p world).2.2 = world := by
  unfold active_mut
  simp [tree_no_world]
  split <;> simp

@[simp]
theorem null_set_active (uid : _root_.Object.UID) (k : ActiveTreeKey) (v : _root_.essey_v4_pool.Merkle_tree.Tree)
    (w : World) :
    entriesOf nullCode (_root_.Dynamic_field.set ActiveTreeKey _root_.essey_v4_pool.Merkle_tree.Tree uid k v w) =
      entriesOf nullCode w :=
  entriesOf_set _ (by intro h; cases h) uid k v w

@[simp]
theorem leaf_set_active (uid : _root_.Object.UID) (k : ActiveTreeKey) (v : _root_.essey_v4_pool.Merkle_tree.Tree)
    (w : World) :
    entriesOf leafCode (_root_.Dynamic_field.set ActiveTreeKey _root_.essey_v4_pool.Merkle_tree.Tree uid k v w) =
      entriesOf leafCode w :=
  entriesOf_set _ (by intro h; cases h) uid k v w

/-- What inserting leaves never writes: the pool's balance, its nullifier table, and the state book's fields. -/
def frame (x : Mutation (Pool t) × World) :
    _root_.Balance.Balance t × _root_.Table.Table (BoundedNat (2^256)) Bool × List DfEntry × List DfEntry :=
  (x.1.val.balance, x.1.val.nullifiers, entriesOf nullCode x.2, entriesOf leafCode x.2)

/-- Past the last pair the insert loop hands back the pool and the world it was given. -/
theorem insert_loop_done (p : Mutation (Pool t)) (i n shift : BoundedNat (2^64)) (world world_0 : World)
    (pool : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
    (h : BoundedNat.lt i n = false) :
    frame t (insert_leaves.while_0 t p i world pool n shift leaves encs world_0) = frame t (p, world) := by
  unfold insert_leaves.while_0
  simp [h, insert_leaves.while_0.after]

/-- One pass of the insert loop writes the tree, the active-tree field and two events. -/
theorem insert_loop_step (p : Mutation (Pool t)) (i n shift : BoundedNat (2^64)) (world world_0 : World)
    (pool : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
    (h : BoundedNat.lt i n = true)
    (ih : ∀ (p' : Mutation (Pool t)) (world' : World),
      frame t (insert_leaves.while_0 t p' (BoundedNat.add i (2 : BoundedNat (2^64))) world' pool n shift leaves encs
        world_0) = frame t (p', world')) :
    frame t (insert_leaves.while_0 t p i world pool n shift leaves encs world_0) = frame t (p, world) := by
  unfold insert_leaves.while_0
  simp only [h, ↓reduceIte, ih, active_mut_pool, active_mut_world]
  unfold frame
  repeat' split
  all_goals simp

/-- Four leaves are two passes of the insert loop. -/
theorem insert_leaves_frame (p : Mutation (Pool t)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h4 : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) leaves) (4 : BoundedNat (2^64)) = true)
    (hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true) :
    frame t (insert_leaves t p leaves encs world) = frame t (p, world) := by
  have hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val = 4 := Nat.eq_of_beq_eq_true h4
  unfold insert_leaves
  simp only [hv, ↓reduceIte, tree_no_world]
  apply insert_loop_step
  · show Nat.blt _ _ = true
    rw [hn]
    rfl
  intro p1 w1
  apply insert_loop_step
  · show Nat.blt _ _ = true
    rw [hn]
    rfl
  intro p2 w2
  apply insert_loop_done
  show Nat.blt _ _ = false
  rw [hn]
  rfl

theorem mark_spent_version (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    (mark_spent t p root n0 n1 world).1.val.version = p.val.version := by
  unfold mark_spent
  simp

/-- `mark_spent` adds its two nullifiers to the table and writes two events (`pool.move` `mark_spent`). -/
theorem mark_spent_frame (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    frame t (mark_spent t p root n0 n1 world) =
      (p.val.balance,
        _root_.Table.add (BoundedNat (2^256)) Bool (_root_.Table.add (BoundedNat (2^256)) Bool p.val.nullifiers n0
          true) n1 true,
        entriesOf nullCode world, entriesOf leafCode world) := by
  unfold frame mark_spent
  simp [check_spend_world]

/-- `table::add` keeps every key the table had. -/
theorem contains_add (tbl : _root_.Table.Table (BoundedNat (2^256)) Bool) (k n : BoundedNat (2^256)) (v : Bool)
    (h : _root_.Table.contains (BoundedNat (2^256)) Bool tbl n = true) :
    _root_.Table.contains (BoundedNat (2^256)) Bool (_root_.Table.add (BoundedNat (2^256)) Bool tbl k v) n = true := by
  unfold _root_.Table.contains _root_.Table.add at *
  simp only [List.find?_append]
  cases hf : List.find? (fun kv => kv.1 == n) tbl.dynamic_fields with
  | some kv => simp
  | none =>
    rw [hf] at h
    cases h

variable (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]

/-- R3 as the loan package uses it: a `room_apply` that returns keeps the pool's balance, marks `nulls[0]` and
`nulls[1]` spent, and leaves every state book's nullifier fields and leaf records as they were. -/
theorem room_apply_frame (p : Mutation (Pool t)) (wit : w) (root : BoundedNat (2^256))
    (nulls leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_apply.aborts t w p wit root nulls leaves encs world = .NoAbort) :
    (room_apply t w p wit root nulls leaves encs world).1.val.balance = p.val.balance ∧
    is_spent t (room_apply t w p wit root nulls leaves encs world).1.val
      (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64))) = true ∧
    is_spent t (room_apply t w p wit root nulls leaves encs world).1.val
      (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64))) = true ∧
    SameBook world (room_apply t w p wit root nulls leaves encs world).2 := by
  have h2 : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) nulls) (2 : BoundedNat (2^64)) = true := by
    cases hc : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) nulls) (2 : BoundedNat (2^64))
    · exfalso
      revert h
      unfold room_apply.aborts
      simp only [hc]
      repeat' split
      all_goals simp_all
    · rfl
  have h4 : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) leaves) (4 : BoundedNat (2^64)) = true := by
    cases hc : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) leaves) (4 : BoundedNat (2^64))
    · exfalso
      revert h
      unfold room_apply.aborts
      simp only [h2, hc]
      repeat' split
      all_goals simp_all
    · rfl
  have hroom : (room_for t p.val ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      (2 : BoundedNat (2^128)) false world).1 = true := by
    cases hc : (room_for t p.val ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      (2 : BoundedNat (2^128)) false world).1
    · exfalso
      revert h
      unfold room_apply.aborts
      simp only [h2, h4, hc]
      repeat' split
      all_goals simp_all
    · rfl
  have hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true := by
    cases hc : BoundedNat.eq p.val.version (2 : BoundedNat (2^16))
    · exfalso
      revert h
      unfold room_apply.aborts insert_leaves.aborts
      simp only [h2, h4, hroom, mark_spent_version, hc]
      repeat' split
      all_goals simp_all
    · rfl
  have hf : frame t (room_apply t w p wit root nulls leaves encs world) =
      (p.val.balance,
        _root_.Table.add (BoundedNat (2^256)) Bool (_root_.Table.add (BoundedNat (2^256)) Bool p.val.nullifiers
          (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64))) true)
          (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64))) true,
        entriesOf nullCode world, entriesOf leafCode world) := by
    unfold room_apply
    simp only [h2, h4, hroom, ↓reduceIte, room_for_world]
    rw [insert_leaves_frame t _ _ _ _ h4 (by rw [mark_spent_version]; exact hv), mark_spent_frame]
  unfold frame at hf
  simp only [Prod.mk.injEq] at hf
  obtain ⟨hb, hn, he1, he2⟩ := hf
  refine ⟨hb, ?_, ?_, he1, he2⟩
  · unfold is_spent
    rw [hn]
    exact contains_add _ _ _ _ (table_contains_add_same _ _ _ _ _)
  · unfold is_spent
    rw [hn]
    exact table_contains_add_same _ _ _ _ _

end Pool

theorem consume_pass_world (pass : _root_.essey_v4_membership.Membership.Membership) (st_null : BoundedNat (2^256))
    (world : World) : consume_pass pass st_null world = world := by
  unfold consume_pass pass_room
  simp [_root_.Address.from_u256]

theorem keeper_key_id_world (leaf : BoundedNat (2^256)) (world : World) :
    (_root_.essey_v4.Outer.keeper_key_id leaf world).2 = world := rfl

theorem package_id_world (world : World) : (_root_.essey_v4.Outer.package_id world).2 = world := rfl

theorem parse_for_world (leaf : BoundedNat (2^256)) (bytes : List (BoundedNat (2^8))) (world : World) :
    (_root_.essey_v4.Outer.parse_for leaf bytes world).2 = world := by
  unfold _root_.essey_v4.Outer.parse_for
  simp only [keeper_key_id_world, package_id_world]
  repeat' split
  all_goals rfl

/-- One call of `action::act<C, L>`: its arguments in the order of `action.move:110-139`, and the world. -/
structure Call (t0 t1 : Type) where
  book : Mutation _root_.essey_v4.State_book.StateBook
  pool_l : Mutation (Pool t1)
  pool_c : Mutation (Pool t0)
  m : _root_.essey_v3_market.Market.Market t0 t1
  r : _root_.essey_v3_market.Price.Reading
  cfg_l : _root_.essey_v3_config.Fee_config.FeeConfig t1
  cfg_c : _root_.essey_v3_config.Fee_config.FeeConfig t0
  pass : _root_.essey_v4_membership.Membership.Membership
  proof : List (BoundedNat (2^8))
  st_root : BoundedNat (2^256)
  st_null : BoundedNat (2^256)
  st_leaf : BoundedNat (2^256)
  root_l : BoundedNat (2^256)
  nulls_l : List (BoundedNat (2^256))
  leaves_l : List (BoundedNat (2^256))
  encs_l : List (List (BoundedNat (2^8)))
  root_c : BoundedNat (2^256)
  nulls_c : List (BoundedNat (2^256))
  leaves_c : List (BoundedNat (2^256))
  encs_c : List (List (BoundedNat (2^8)))
  delivery : List (BoundedNat (2^256))
  h1 : BoundedNat (2^256)
  p_down : BoundedNat (2^64)
  p_up_spot : BoundedNat (2^64)
  p_up_ema : BoundedNat (2^64)
  now_s : BoundedNat (2^64)
  blobs : List (List (BoundedNat (2^8)))
  clock : _root_.Clock.Clock
  world : World

namespace Call

noncomputable section

variable {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
variable {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
variable (a : Call t0 t1)

abbrev aborts : _root_.Abort.AbortResult _root_.Abort.AbortCode :=
  act.aborts t0 t1 a.book a.pool_l a.pool_c a.m a.r a.cfg_l a.cfg_c a.pass a.proof a.st_root a.st_null a.st_leaf
    a.root_l a.nulls_l a.leaves_l a.encs_l a.root_c a.nulls_c a.leaves_c a.encs_c a.delivery a.h1 a.p_down
    a.p_up_spot a.p_up_ema a.now_s a.blobs a.clock a.world

abbrev run :=
  act t0 t1 a.book a.pool_l a.pool_c a.m a.r a.cfg_l a.cfg_c a.pass a.proof a.st_root a.st_null a.st_leaf
    a.root_l a.nulls_l a.leaves_l a.encs_l a.root_c a.nulls_c a.leaves_c a.encs_c a.delivery a.h1 a.p_down
    a.p_up_spot a.p_up_ema a.now_s a.blobs a.clock a.world

/-- `checked_publics` as `act_by!` calls it (`action.move:350-353`): on the two pools as they are before any write,
this call's own arguments, slot 0 and the pinned keeper key (`action.move:141`). `.1` is the public-input bytes,
`.2.1` is `ext`. -/
abbrev publics :=
  checked_publics t0 t1 a.pool_l.val a.pool_c.val a.m a.r a.cfg_l a.cfg_c a.st_root a.st_null a.st_leaf a.root_l
    a.nulls_l a.leaves_l a.encs_l a.root_c a.nulls_c a.leaves_c a.encs_c a.delivery a.h1 a.p_down a.p_up_spot
    a.p_up_ema a.now_s a.blobs a.clock (0 : BoundedNat (2^256)) _root_.essey_v4.Keeper_key.point.1
    _root_.essey_v4.Keeper_key.point.2 (0 : BoundedNat (2^256)) a.world

/-- The keeper's outer layer `apply_by!` parses from `blobs[OUTER_SLOT]` (`action.move:455`). -/
abbrev outer : _root_.seal_.Bf_hmac_encryption.EncryptedObject :=
  (_root_.essey_v4.Outer.parse_for a.st_leaf
    (_root_.MoveVector.borrow (List (BoundedNat (2^8))) a.blobs (2 : BoundedNat (2^64))) a.world).1

/-- The book write (`action.move:456`). -/
abbrev applied :=
  _root_.essey_v4.State_book.apply_ a.book a.st_root a.st_null a.st_leaf a.delivery a.h1 a.outer a.publics.2.1
    a.world

/-- The loan pool's room call (`action.move:457`). -/
abbrev roomL :=
  room_apply t1 LoanW4 a.pool_l ({ dummy_field := false } : LoanW4) a.root_l a.nulls_l a.leaves_l a.encs_l
    a.applied.2.2

/-- The collateral pool's room call (`action.move:458`). -/
abbrev roomC :=
  room_apply t0 LoanW4 a.pool_c ({ dummy_field := false } : LoanW4) a.root_c a.nulls_c a.leaves_c a.encs_c
    a.roomL.2

theorem checked_publics_world : a.publics.2.2 = a.world := by
  unfold publics checked_publics publics_of _root_.essey_v4.Digests.ext
  simp [_root_.Hash.keccak256]
  repeat' split
  all_goals rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- L2.31 and R4 for `act`: a call that returns verified the proof over `publics` (`action.move:452`), then made
the book write and the two room calls, each of which returned. -/
theorem noabort (h : a.aborts = .NoAbort) :
    _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = true ∧
    _root_.essey_v4.State_book.apply_.aborts a.book a.st_root a.st_null a.st_leaf a.delivery a.h1 a.outer
      a.publics.2.1 a.world = .NoAbort ∧
    room_apply.aborts t1 LoanW4 a.pool_l ({ dummy_field := false } : LoanW4) a.root_l a.nulls_l a.leaves_l a.encs_l
      a.applied.2.2 = .NoAbort ∧
    room_apply.aborts t0 LoanW4 a.pool_c ({ dummy_field := false } : LoanW4) a.root_c a.nulls_c a.leaves_c a.encs_c
      a.roomL.2 = .NoAbort := by
  have hw := checked_publics_world a
  unfold aborts act.aborts act.aborts.cont_0 at h
  simp only [consume_pass_world, assert_new_business_room_world, parse_for_world, hw] at h
  cases hv : _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof
  · exfalso
    revert h
    simp only [hv]
    repeat' split
    all_goals simp_all
  · simp only [hv, ↓reduceIte] at h
    cases ha : _root_.essey_v4.State_book.apply_.aborts a.book a.st_root a.st_null a.st_leaf a.delivery a.h1
        a.outer a.publics.2.1 a.world with
    | Aborted c =>
      exfalso
      revert h
      simp only [ha]
      repeat' split
      all_goals simp_all
    | NoAbort =>
      cases hl : room_apply.aborts t1 LoanW4 a.pool_l ({ dummy_field := false } : LoanW4) a.root_l a.nulls_l
          a.leaves_l a.encs_l a.applied.2.2 with
      | Aborted c =>
        exfalso
        revert h
        simp only [ha, hl]
        repeat' split
        all_goals simp_all
      | NoAbort =>
        cases hc : room_apply.aborts t0 LoanW4 a.pool_c ({ dummy_field := false } : LoanW4) a.root_c a.nulls_c
            a.leaves_c a.encs_c a.roomL.2 with
        | Aborted c =>
          exfalso
          revert h
          simp only [ha, hl, hc]
          repeat' split
          all_goals simp_all
        | NoAbort => exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- X2 for `act`: the book, the two pools and the world a returning call hands back are those of the book write
and the two room calls, plus one event. -/
theorem run_eq (h : a.aborts = .NoAbort) :
    a.run.1 = a.applied.2.1 ∧ a.run.2.1 = a.roomL.1 ∧ a.run.2.2.1 = a.roomC.1 ∧
    ∃ e : Acted, a.run.2.2.2 = _root_.Event.emit Acted e a.roomC.2 := by
  obtain ⟨hv, _, _, _⟩ := noabort a h
  have hw := checked_publics_world a
  unfold run act
  simp only [consume_pass_world, assert_new_business_room_world, parse_for_world, hw, hv, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, _, rfl⟩

/-- L2.31, proof gate: `act` returns only if `loan_action_vk::verify` returned true on the public inputs
`checked_publics` built from this call's arguments, and this call's proof bytes. -/
theorem verified (h : a.aborts = .NoAbort) :
    _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = true := (noabort a h).1

/-- The same gate read the other way: when `verify` refuses the proof, `act` aborts. -/
theorem refused (hv : _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = false) :
    a.aborts ≠ .NoAbort := by
  intro h
  rw [verified a h] at hv
  cases hv

/-- X2, book side: after `act` returns, `st_null` is spent and `st_leaf` holds the record
`{delivery, h1, outer, ext, faulted: false}`, where `ext` is the digest `checked_publics` returned; before it
`st_null` was unspent and `st_leaf` had no record. -/
theorem book_effect (h : a.aborts = .NoAbort) :
    ¬ Spent a.book.val a.world a.st_null ∧ ¬ Leafed a.book.val a.world a.st_leaf ∧
    Spent a.run.1.val a.run.2.2.2 a.st_null ∧ Leafed a.run.1.val a.run.2.2.2 a.st_leaf ∧
    (_root_.Dynamic_field.borrow _root_.essey_v4.State_book.LeafKey _root_.essey_v4.State_book.Record
      a.run.1.val.id { leaf := a.st_leaf } a.run.2.2.2).1 = recordOf a.delivery a.h1 a.outer a.publics.2.1 := by
  obtain ⟨_, ha, hl, hc⟩ := noabort a h
  obtain ⟨hb, _, _, e, hwe⟩ := run_eq a h
  obtain ⟨hn0, hl0, hs, hlf, hrec⟩ := apply_once a.book a.st_root a.st_null a.st_leaf a.delivery a.h1 a.outer
    a.publics.2.1 a.world ha
  obtain ⟨_, _, _, sl⟩ := room_apply_frame t1 LoanW4 a.pool_l _ a.root_l a.nulls_l a.leaves_l a.encs_l _ hl
  obtain ⟨_, _, _, sc⟩ := room_apply_frame t0 LoanW4 a.pool_c _ a.root_c a.nulls_c a.leaves_c a.encs_c _ hc
  have same : SameBook a.applied.2.2 a.run.2.2.2 := by
    rw [hwe]
    exact sameBook_trans sl sc
  refine ⟨hn0, hl0, ?_, ?_, ?_⟩
  · rw [hb]
    exact (spent_of_same rfl same.1 a.st_null).mpr hs
  · rw [hb]
    exact (leafed_of_same rfl same.2 a.st_leaf).mpr hlf
  · rw [hb, borrow_of_entries _ _ same.2]
    exact hrec

/-- X2 and R4, pool side: the pools `act` hands back are the results of `room_apply` under the witness `LoanW4`
on this call's rows; each call returned, kept the pool's balance and marked both of its nullifiers spent. -/
theorem pools_effect (h : a.aborts = .NoAbort) :
    a.run.2.1 = a.roomL.1 ∧ a.run.2.2.1 = a.roomC.1 ∧
    room_apply.aborts t1 LoanW4 a.pool_l ({ dummy_field := false } : LoanW4) a.root_l a.nulls_l a.leaves_l a.encs_l
      a.applied.2.2 = .NoAbort ∧
    room_apply.aborts t0 LoanW4 a.pool_c ({ dummy_field := false } : LoanW4) a.root_c a.nulls_c a.leaves_c a.encs_c
      a.roomL.2 = .NoAbort ∧
    a.run.2.1.val.balance = a.pool_l.val.balance ∧ a.run.2.2.1.val.balance = a.pool_c.val.balance ∧
    is_spent t1 a.run.2.1.val (_root_.MoveVector.borrow (BoundedNat (2^256)) a.nulls_l (0 : BoundedNat (2^64)))
      = true ∧
    is_spent t1 a.run.2.1.val (_root_.MoveVector.borrow (BoundedNat (2^256)) a.nulls_l (1 : BoundedNat (2^64)))
      = true ∧
    is_spent t0 a.run.2.2.1.val (_root_.MoveVector.borrow (BoundedNat (2^256)) a.nulls_c (0 : BoundedNat (2^64)))
      = true ∧
    is_spent t0 a.run.2.2.1.val (_root_.MoveVector.borrow (BoundedNat (2^256)) a.nulls_c (1 : BoundedNat (2^64)))
      = true := by
  obtain ⟨_, _, hl, hc⟩ := noabort a h
  obtain ⟨_, hpl, hpc, _⟩ := run_eq a h
  obtain ⟨bl, l0, l1, _⟩ := room_apply_frame t1 LoanW4 a.pool_l _ a.root_l a.nulls_l a.leaves_l a.encs_l _ hl
  obtain ⟨bc, c0, c1, _⟩ := room_apply_frame t0 LoanW4 a.pool_c _ a.root_c a.nulls_c a.leaves_c a.encs_c _ hc
  rw [hpl, hpc]
  exact ⟨rfl, rfl, hl, hc, bl, bc, l0, l1, c0, c1⟩

/-- A returning `act` is one `apply` step of the book followed by changes outside it, so the sequence theorems of
`Proofs.BookSpend` cover it. -/
theorem steps (h : a.aborts = .NoAbort) : Steps (a.book.val, a.world) (a.run.1.val, a.run.2.2.2) := by
  obtain ⟨_, ha, hl, hc⟩ := noabort a h
  obtain ⟨hb, _, _, e, hwe⟩ := run_eq a h
  obtain ⟨_, _, _, sl⟩ := room_apply_frame t1 LoanW4 a.pool_l _ a.root_l a.nulls_l a.leaves_l a.encs_l _ hl
  obtain ⟨_, _, _, sc⟩ := room_apply_frame t0 LoanW4 a.pool_c _ a.root_c a.nulls_c a.leaves_c a.encs_c _ hc
  have same : SameBook a.applied.2.2 a.run.2.2.2 := by
    rw [hwe]
    exact sameBook_trans sl sc
  rw [hb]
  exact Steps.tail (Steps.tail (Steps.refl _) (Step.apply a.book a.st_root a.st_null a.st_leaf a.delivery a.h1
    a.outer a.publics.2.1 a.world ha)) (Step.outside _ _ _ same)

end

end Call

/-- L2.30 across `act`: once a call has returned, no later call that returns presents its `st_null` or its
`st_leaf`, whatever book functions and outside changes run in between. -/
theorem no_second_act {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
    {u0 : Type} [DecidableEq u0] [Inhabited u0] [HasCode _root_.TyCode u0]
    {u1 : Type} [DecidableEq u1] [Inhabited u1] [HasCode _root_.TyCode u1]
    (a : Call t0 t1) (b : Call u0 u1) (ha : a.aborts = .NoAbort)
    (hs : Steps (a.run.1.val, a.run.2.2.2) (b.book.val, b.world)) (hb : b.aborts = .NoAbort) :
    b.st_null ≠ a.st_null ∧ b.st_leaf ≠ a.st_leaf := by
  obtain ⟨_, _, hsp, hlf, _⟩ := Call.book_effect a ha
  obtain ⟨hns, hnl, _, _, _⟩ := Call.book_effect b hb
  have k := spent_stays_spent hs
  exact ⟨fun e => hns (e ▸ k.1 a.st_null hsp), fun e => hnl (e ▸ k.2 a.st_leaf hlf)⟩

end Proofs.LoanAct
