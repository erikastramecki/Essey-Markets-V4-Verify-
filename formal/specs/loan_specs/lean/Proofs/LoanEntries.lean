import essey_v4.Action
import Proofs.LoanAct

/-! `action::act_pair`, `action::act_unpriced` and `action::act_unpriced_standin` (L2.26, L2.30, L2.31, R4, X2) over
the generated model: what a call that returns has checked and written. The live V4 run sends every loan action
through `act_pair`. The section `TimeGrid` restates, for this package's copy of the action model, `clockS`,
`assert_now_eq`, `assert_now_returns_iff` and `publics_of_checks_now` of
`formal/specs/loan_math_specs/lean/Proofs/TimeGrid.lean` at 0f42ff5b0 (a spec package cannot import another package's
proofs). -/
namespace Proofs.LoanEntries

open essey_v4.Action essey_v4_pool.Pool Proofs.BookSpend

set_option linter.unusedSimpArgs false

section TimeGrid

/-- The clock's whole second. -/
def clockS (clock : _root_.Clock.Clock) : Nat := clock.timestamp_ms.val / 1000

/-- `assert_now` as one expression: the grid test first, then the window. -/
theorem assert_now_eq (now_s : BoundedNat (2^64)) (clock : _root_.Clock.Clock) :
    assert_now.aborts now_s clock =
      if now_s.val % 15 = 0 then
        if now_s.val ≤ clockS clock ∧ clockS clock - now_s.val ≤ 120 then .NoAbort
        else .Aborted { code := large_uint_u64_47054 }
      else .Aborted { code := large_uint_u64_47053 } := by
  have v15 : (15 : BoundedNat (2^64)).val = 15 := rfl
  have v0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have v1000 : (1000 : BoundedNat (2^64)).val = 1000 := rfl
  have v120 : (120 : BoundedNat (2^64)).val = 120 := rfl
  unfold clockS
  by_cases h1 : now_s.val % 15 = 0
  · by_cases h2 : now_s.val ≤ clock.timestamp_ms.val / 1000
    · have h2' : ¬ clock.timestamp_ms.val / 1000 < now_s.val := Nat.not_lt.mpr h2
      by_cases h3 : clock.timestamp_ms.val / 1000 - now_s.val ≤ 120
      · simp [assert_now.aborts, assert_now.aborts.cont_0.cont_0, _root_.Clock.timestamp_ms, BoundedNat.mod,
          BoundedNat.div, BoundedNat.sub, v15, v0, v1000, v120, h1, h2, h2', h3]
      · simp [assert_now.aborts, assert_now.aborts.cont_0.cont_0, _root_.Clock.timestamp_ms, BoundedNat.mod,
          BoundedNat.div, BoundedNat.sub, v15, v0, v1000, v120, h1, h2, h2', h3]
    · simp [assert_now.aborts, assert_now.aborts.cont_0.cont_0, _root_.Clock.timestamp_ms, BoundedNat.mod,
        BoundedNat.div, BoundedNat.sub, v15, v0, v1000, v120, h1, h2]
  · simp [assert_now.aborts, assert_now.aborts.cont_0.cont_0, _root_.Clock.timestamp_ms, BoundedNat.mod,
      BoundedNat.div, BoundedNat.sub, v15, v0, v1000, v120, h1]

/-- L2.26: `assert_now` returns exactly when `now_s` is a multiple of 15, not ahead of the clock's second and at most
120 s behind it. -/
theorem assert_now_returns_iff (now_s : BoundedNat (2^64)) (clock : _root_.Clock.Clock) :
    assert_now.aborts now_s clock = .NoAbort ↔
      now_s.val % 15 = 0 ∧ now_s.val ≤ clockS clock ∧ clockS clock - now_s.val ≤ 120 := by
  rw [assert_now_eq]
  by_cases h1 : now_s.val % 15 = 0
  · by_cases h2 : now_s.val ≤ clockS clock ∧ clockS clock - now_s.val ≤ 120
    · simp [h1, h2]
    · constructor
      · intro h
        rw [if_pos h1, if_neg h2] at h
        cases h
      · intro h
        exact absurd h.2 h2
  · simp [h1]

/-- `publics_of` runs `assert_now` first (`action.move:612`): it returns only if `assert_now` does. -/
theorem publics_of_checks_now
    (h_dir_ab : BoundedNat (2^256)) (h_dir_ba : BoundedNat (2^256)) (st_root : BoundedNat (2^256))
    (st_null : BoundedNat (2^256)) (st_leaf : BoundedNat (2^256)) (root_x : BoundedNat (2^256))
    (nulls_x : (List (BoundedNat (2^256)))) (leaves_x : (List (BoundedNat (2^256))))
    (encs_x : (List (List (BoundedNat (2^8))))) (root_y : BoundedNat (2^256))
    (nulls_y : (List (BoundedNat (2^256)))) (leaves_y : (List (BoundedNat (2^256))))
    (encs_y : (List (List (BoundedNat (2^8))))) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256))
    (now_s : BoundedNat (2^64)) (blobs : (List (List (BoundedNat (2^8))))) (clock : _root_.Clock.Clock)
    (slot : BoundedNat (2^256)) (kx : BoundedNat (2^256)) (ky : BoundedNat (2^256))
    (fault_root : BoundedNat (2^256)) (imt_root : BoundedNat (2^256)) (world : World)
    (h : publics_of.aborts
      h_dir_ab h_dir_ba st_root st_null st_leaf root_x nulls_x leaves_x encs_x root_y nulls_y leaves_y encs_y
      delivery h1 now_s blobs clock slot kx ky fault_root imt_root world = .NoAbort) :
    assert_now.aborts now_s clock = .NoAbort := by
  unfold publics_of.aborts at h
  cases hn : assert_now.aborts now_s clock with
  | NoAbort => rfl
  | Aborted c => simp [hn] at h

/-- The three tests of `assert_now` (`action.move:675-677`) as the spec states them, from a returning call. -/
theorem assert_now_tests (now_s : BoundedNat (2^64)) (clock : _root_.Clock.Clock)
    (h : assert_now.aborts now_s clock = .NoAbort) :
    BoundedNat.eq (BoundedNat.mod now_s (15 : BoundedNat (2^64))) (0 : BoundedNat (2^64)) = true ∧
    BoundedNat.le now_s (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64))) = true ∧
    BoundedNat.le (BoundedNat.sub (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64))) now_s)
      (120 : BoundedNat (2^64)) = true := by
  have v15 : (15 : BoundedNat (2^64)).val = 15 := rfl
  have v0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have v1000 : (1000 : BoundedNat (2^64)).val = 1000 := rfl
  have v120 : (120 : BoundedNat (2^64)).val = 120 := rfl
  obtain ⟨h1, h2, h3⟩ := (assert_now_returns_iff now_s clock).mp h
  unfold clockS at h2 h3
  have h2' : ¬ clock.timestamp_ms.val / 1000 < now_s.val := Nat.not_lt.mpr h2
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [BoundedNat.eq, BoundedNat.le, BoundedNat.mod, BoundedNat.div, BoundedNat.sub, _root_.Clock.timestamp_ms,
      v15, v0, v1000, v120, h1, h2, h2', h3]

end TimeGrid

section Worlds

theorem is_known_fault_root_world (b : _root_.essey_v4.State_book.StateBook) (r : BoundedNat (2^256)) (w : World) :
    (_root_.essey_v4.State_book.is_known_fault_root b r w).2 = w := by
  unfold _root_.essey_v4.State_book.is_known_fault_root
  simp [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]
  split <;> rfl

theorem publics_of_world (h_dir_ab h_dir_ba st_root st_null st_leaf root_x : BoundedNat (2^256))
    (nulls_x leaves_x : List (BoundedNat (2^256))) (encs_x : List (List (BoundedNat (2^8))))
    (root_y : BoundedNat (2^256)) (nulls_y leaves_y : List (BoundedNat (2^256)))
    (encs_y : List (List (BoundedNat (2^8)))) (delivery : List (BoundedNat (2^256))) (h1 : BoundedNat (2^256))
    (now_s : BoundedNat (2^64)) (blobs : List (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock)
    (slot kx ky fault_root imt_root : BoundedNat (2^256)) (world : World) :
    (publics_of h_dir_ab h_dir_ba st_root st_null st_leaf root_x nulls_x leaves_x encs_x root_y nulls_y leaves_y
      encs_y delivery h1 now_s blobs clock slot kx ky fault_root imt_root world).2.2 = world := by
  unfold publics_of _root_.essey_v4.Digests.ext
  simp [_root_.Hash.keccak256]
  repeat' split
  all_goals rfl

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

theorem in_reserve_world (p : Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    (_root_.essey_v4.Unpriced.in_reserve t p pairs world).2 = world := by
  have h := Proofs.LoanAct.active_world t p world
  unfold _root_.essey_v4.Unpriced.in_reserve next_index
  generalize active t p world = x at h ⊢
  obtain ⟨a, b⟩ := x
  exact h

/-- The unpriced lane's door (`unpriced.move` `assert_open`) reads and never writes. -/
theorem assert_open_world (down : Bool) (p : Pool t) (pairs : BoundedNat (2^64)) (world : World) :
    _root_.essey_v4.Unpriced.assert_open t down p pairs world = world := by
  have h := in_reserve_world t p pairs world
  unfold _root_.essey_v4.Unpriced.assert_open
  cases down
  · simp only [Bool.false_eq_true, ↓reduceIte]
    generalize _root_.essey_v4.Unpriced.in_reserve t p pairs world = x at h ⊢
    obtain ⟨a, b⟩ := x
    dsimp only at h ⊢
    subst h
    split <;> rfl
  · rfl

end Worlds

section Door

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- The forward half of `assert_open_returns_iff` in `formal/specs/price_specs/lean/Proofs/DoorFacts.lean:306-319` at
4847d760d, restated for this package's copy of the model: `assert_open` (`unpriced.move:30-32`) returns only if the
feed was down or `in_reserve` held. -/
theorem assert_open_open (down : Bool) (p : Pool t) (pairs : BoundedNat (2^64)) (world : World)
    (h : _root_.essey_v4.Unpriced.assert_open.aborts t down p pairs world = .NoAbort) :
    down = true ∨ (_root_.essey_v4.Unpriced.in_reserve t p pairs world).1 = true := by
  unfold _root_.essey_v4.Unpriced.assert_open.aborts _root_.essey_v4.Unpriced.assert_open.aborts.cont_0 at h
  cases down with
  | true => exact Or.inl rfl
  | false =>
    right
    revert h
    rcases hir : _root_.essey_v4.Unpriced.in_reserve t p pairs world with ⟨b, w1⟩
    cases _root_.essey_v4.Unpriced.in_reserve.aborts t p pairs world <;> cases b <;> simp

end Door

/-- The writes of `apply_by!` (`action.move:452-459`) once `verify` has accepted: the book write over the outer
layer and `ext`, then `room_apply` under `LoanW4` on pool X's rows (public slot 2) and pool Y's (slot 3). -/
structure Writes (tx ty : Type) where
  book : Mutation _root_.essey_v4.State_book.StateBook
  pool_x : Mutation (Pool tx)
  pool_y : Mutation (Pool ty)
  st_root : BoundedNat (2^256)
  st_null : BoundedNat (2^256)
  st_leaf : BoundedNat (2^256)
  root_x : BoundedNat (2^256)
  nulls_x : List (BoundedNat (2^256))
  leaves_x : List (BoundedNat (2^256))
  encs_x : List (List (BoundedNat (2^8)))
  root_y : BoundedNat (2^256)
  nulls_y : List (BoundedNat (2^256))
  leaves_y : List (BoundedNat (2^256))
  encs_y : List (List (BoundedNat (2^8)))
  delivery : List (BoundedNat (2^256))
  h1 : BoundedNat (2^256)
  outer : _root_.seal_.Bf_hmac_encryption.EncryptedObject
  ext : BoundedNat (2^256)
  world : World

namespace Writes

noncomputable section

variable {tx : Type} [DecidableEq tx] [Inhabited tx] [HasCode _root_.TyCode tx]
variable {ty : Type} [DecidableEq ty] [Inhabited ty] [HasCode _root_.TyCode ty]
variable (x : Writes tx ty)

/-- `book.apply` (`action.move:456`). -/
abbrev applied :=
  _root_.essey_v4.State_book.apply_ x.book x.st_root x.st_null x.st_leaf x.delivery x.h1 x.outer x.ext x.world

/-- `room_apply` on pool X (`action.move:457`). -/
abbrev roomX :=
  room_apply tx LoanW4 x.pool_x ({ dummy_field := false } : LoanW4) x.root_x x.nulls_x x.leaves_x x.encs_x
    x.applied.2.2

/-- `room_apply` on pool Y (`action.move:458`). -/
abbrev roomY :=
  room_apply ty LoanW4 x.pool_y ({ dummy_field := false } : LoanW4) x.root_y x.nulls_y x.leaves_y x.encs_y x.roomX.2

/-- A call ran these writes and handed back `r`: each of the three returned, `r` holds the book and pools they
returned, and its world differs from theirs by no nullifier field or leaf record (the entry's event). -/
def Ran (r : Mutation _root_.essey_v4.State_book.StateBook × Mutation (Pool tx) × Mutation (Pool ty) × World) : Prop :=
  _root_.essey_v4.State_book.apply_.aborts x.book x.st_root x.st_null x.st_leaf x.delivery x.h1 x.outer x.ext
    x.world = .NoAbort ∧
  room_apply.aborts tx LoanW4 x.pool_x ({ dummy_field := false } : LoanW4) x.root_x x.nulls_x x.leaves_x x.encs_x
    x.applied.2.2 = .NoAbort ∧
  room_apply.aborts ty LoanW4 x.pool_y ({ dummy_field := false } : LoanW4) x.root_y x.nulls_y x.leaves_y x.encs_y
    x.roomX.2 = .NoAbort ∧
  r.1 = x.applied.2.1 ∧ r.2.1 = x.roomX.1 ∧ r.2.2.1 = x.roomY.1 ∧ SameBook x.roomY.2 r.2.2.2

variable {x}
variable {r : Mutation _root_.essey_v4.State_book.StateBook × Mutation (Pool tx) × Mutation (Pool ty) × World}

/-- X2, book side: `st_null` was unspent and `st_leaf` had no record before; after, `st_null` is spent and
`st_leaf` holds `{delivery, h1, outer, ext, faulted: false}`. -/
theorem book_effect (h : x.Ran r) :
    ¬ Spent x.book.val x.world x.st_null ∧ ¬ Leafed x.book.val x.world x.st_leaf ∧
    Spent r.1.val r.2.2.2 x.st_null ∧ Leafed r.1.val r.2.2.2 x.st_leaf ∧
    (_root_.Dynamic_field.borrow _root_.essey_v4.State_book.LeafKey _root_.essey_v4.State_book.Record
      r.1.val.id { leaf := x.st_leaf } r.2.2.2).1 = recordOf x.delivery x.h1 x.outer x.ext := by
  obtain ⟨ha, hl, hc, hb, _, _, hwe⟩ := h
  obtain ⟨hn0, hl0, hs, hlf, hrec⟩ := apply_once x.book x.st_root x.st_null x.st_leaf x.delivery x.h1 x.outer
    x.ext x.world ha
  obtain ⟨_, _, _, sl⟩ := Proofs.LoanAct.room_apply_frame tx LoanW4 x.pool_x _ x.root_x x.nulls_x x.leaves_x
    x.encs_x _ hl
  obtain ⟨_, _, _, sc⟩ := Proofs.LoanAct.room_apply_frame ty LoanW4 x.pool_y _ x.root_y x.nulls_y x.leaves_y
    x.encs_y _ hc
  have same : SameBook x.applied.2.2 r.2.2.2 := sameBook_trans (sameBook_trans sl sc) hwe
  refine ⟨hn0, hl0, ?_, ?_, ?_⟩
  · rw [hb]
    exact (spent_of_same rfl same.1 x.st_null).mpr hs
  · rw [hb]
    exact (leafed_of_same rfl same.2 x.st_leaf).mpr hlf
  · rw [hb, borrow_of_entries _ _ same.2]
    exact hrec

/-- X2 and R4, pool side: the pools handed back are the `room_apply` results; each kept its balance and has both of
its nullifiers spent. -/
theorem pools_effect (h : x.Ran r) :
    r.2.1 = x.roomX.1 ∧ r.2.2.1 = x.roomY.1 ∧
    r.2.1.val.balance = x.pool_x.val.balance ∧ r.2.2.1.val.balance = x.pool_y.val.balance ∧
    is_spent tx r.2.1.val (_root_.MoveVector.borrow (BoundedNat (2^256)) x.nulls_x (0 : BoundedNat (2^64))) = true ∧
    is_spent tx r.2.1.val (_root_.MoveVector.borrow (BoundedNat (2^256)) x.nulls_x (1 : BoundedNat (2^64))) = true ∧
    is_spent ty r.2.2.1.val (_root_.MoveVector.borrow (BoundedNat (2^256)) x.nulls_y (0 : BoundedNat (2^64)))
      = true ∧
    is_spent ty r.2.2.1.val (_root_.MoveVector.borrow (BoundedNat (2^256)) x.nulls_y (1 : BoundedNat (2^64)))
      = true := by
  obtain ⟨_, hl, hc, _, hpx, hpy, _⟩ := h
  obtain ⟨bl, l0, l1, _⟩ := Proofs.LoanAct.room_apply_frame tx LoanW4 x.pool_x _ x.root_x x.nulls_x x.leaves_x
    x.encs_x _ hl
  obtain ⟨bc, c0, c1, _⟩ := Proofs.LoanAct.room_apply_frame ty LoanW4 x.pool_y _ x.root_y x.nulls_y x.leaves_y
    x.encs_y _ hc
  rw [hpx, hpy]
  exact ⟨rfl, rfl, bl, bc, l0, l1, c0, c1⟩

/-- The writes are one `apply` step of the book followed by changes outside it. -/
theorem steps (h : x.Ran r) : Steps (x.book.val, x.world) (r.1.val, r.2.2.2) := by
  obtain ⟨ha, hl, hc, hb, _, _, hwe⟩ := h
  obtain ⟨_, _, _, sl⟩ := Proofs.LoanAct.room_apply_frame tx LoanW4 x.pool_x _ x.root_x x.nulls_x x.leaves_x
    x.encs_x _ hl
  obtain ⟨_, _, _, sc⟩ := Proofs.LoanAct.room_apply_frame ty LoanW4 x.pool_y _ x.root_y x.nulls_y x.leaves_y
    x.encs_y _ hc
  rw [hb]
  exact Steps.tail (Steps.tail (Steps.refl _) (Step.apply x.book x.st_root x.st_null x.st_leaf x.delivery x.h1
    x.outer x.ext x.world ha)) (Step.outside _ _ _ (sameBook_trans (sameBook_trans sl sc) hwe))

end

end Writes

/-- What a returning entry did to the book, in the terms of `Proofs.BookSpend`: `null` and `leaf` were new in `pre`,
are spent and stored in `post`, and `post` follows `pre` by book steps. -/
structure Spend where
  pre : BookState
  post : BookState
  null : BoundedNat (2^256)
  leaf : BoundedNat (2^256)
  fresh_null : ¬ Spent pre.1 pre.2 null
  fresh_leaf : ¬ Leafed pre.1 pre.2 leaf
  spent : Spent post.1 post.2 null
  leafed : Leafed post.1 post.2 leaf
  steps : Steps pre post

/-- L2.30 across the entries: once one returning call has spent a nullifier and stored a leaf, no later returning
call, of the same entry or another, presents either, whatever book functions and outside changes run in between. -/
theorem no_second (a b : Spend) (hs : Steps a.post b.pre) : b.null ≠ a.null ∧ b.leaf ≠ a.leaf := by
  have k := spent_stays_spent hs
  exact ⟨fun e => b.fresh_null (e ▸ k.1 a.null a.spent), fun e => b.fresh_leaf (e ▸ k.2 a.leaf a.leafed)⟩

namespace Writes

variable {tx : Type} [DecidableEq tx] [Inhabited tx] [HasCode _root_.TyCode tx]
variable {ty : Type} [DecidableEq ty] [Inhabited ty] [HasCode _root_.TyCode ty]

/-- A returning call's `Spend`. -/
noncomputable def spend {x : Writes tx ty} {r : Mutation _root_.essey_v4.State_book.StateBook × Mutation (Pool tx) × Mutation (Pool ty) × World}
    (h : x.Ran r) : Spend where
  pre := (x.book.val, x.world)
  post := (r.1.val, r.2.2.2)
  null := x.st_null
  leaf := x.st_leaf
  fresh_null := (book_effect h).1
  fresh_leaf := (book_effect h).2.1
  spent := (book_effect h).2.2.1
  leafed := (book_effect h).2.2.2.1
  steps := steps h

end Writes

/-- `act`'s `Spend` (`Proofs/LoanAct.lean` `Call.book_effect`, `Call.steps`). -/
noncomputable def actSpend {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
    (a : Proofs.LoanAct.Call t0 t1) (h : a.aborts = .NoAbort) : Spend where
  pre := (a.book.val, a.world)
  post := (a.run.1.val, a.run.2.2.2)
  null := a.st_null
  leaf := a.st_leaf
  fresh_null := (Proofs.LoanAct.Call.book_effect a h).1
  fresh_leaf := (Proofs.LoanAct.Call.book_effect a h).2.1
  spent := (Proofs.LoanAct.Call.book_effect a h).2.2.1
  leafed := (Proofs.LoanAct.Call.book_effect a h).2.2.2.1
  steps := Proofs.LoanAct.Call.steps a h

/-- One call of `action::act_pair<A, B>`: its arguments in the order of `action.move:152-183`, and the world. -/
structure PairCall (t0 t1 : Type) where
  book : Mutation _root_.essey_v4.State_book.StateBook
  pool_a : Mutation (Pool t0)
  pool_b : Mutation (Pool t1)
  m_ab : _root_.essey_v3_market.Market.Market t0 t1
  m_ba : _root_.essey_v3_market.Market.Market t1 t0
  r_ab : _root_.essey_v3_market.Price.Reading
  r_ba : _root_.essey_v3_market.Price.Reading
  cfg_a : _root_.essey_v3_config.Fee_config.FeeConfig t0
  cfg_b : _root_.essey_v3_config.Fee_config.FeeConfig t1
  pass : _root_.essey_v4_membership.Membership.Membership
  proof : List (BoundedNat (2^8))
  st_root : BoundedNat (2^256)
  fault_root : BoundedNat (2^256)
  st_null : BoundedNat (2^256)
  st_leaf : BoundedNat (2^256)
  root_a : BoundedNat (2^256)
  nulls_a : List (BoundedNat (2^256))
  leaves_a : List (BoundedNat (2^256))
  encs_a : List (List (BoundedNat (2^8)))
  root_b : BoundedNat (2^256)
  nulls_b : List (BoundedNat (2^256))
  leaves_b : List (BoundedNat (2^256))
  encs_b : List (List (BoundedNat (2^8)))
  delivery : List (BoundedNat (2^256))
  h1 : BoundedNat (2^256)
  prices_ab : List (BoundedNat (2^64))
  prices_ba : List (BoundedNat (2^64))
  now_s : BoundedNat (2^64)
  blobs : List (List (BoundedNat (2^8)))
  clock : _root_.Clock.Clock
  world : World

namespace PairCall

noncomputable section

variable {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
variable {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
variable (a : PairCall t0 t1)

abbrev aborts : _root_.Abort.AbortResult _root_.Abort.AbortCode :=
  act_pair.aborts t0 t1 a.book a.pool_a a.pool_b a.m_ab a.m_ba a.r_ab a.r_ba a.cfg_a a.cfg_b a.pass a.proof a.st_root
    a.fault_root a.st_null a.st_leaf a.root_a a.nulls_a a.leaves_a a.encs_a a.root_b a.nulls_b a.leaves_b a.encs_b
    a.delivery a.h1 a.prices_ab a.prices_ba a.now_s a.blobs a.clock a.world

abbrev run :=
  act_pair t0 t1 a.book a.pool_a a.pool_b a.m_ab a.m_ba a.r_ab a.r_ba a.cfg_a a.cfg_b a.pass a.proof a.st_root
    a.fault_root a.st_null a.st_leaf a.root_a a.nulls_a a.leaves_a a.encs_a a.root_b a.nulls_b a.leaves_b a.encs_b
    a.delivery a.h1 a.prices_ab a.prices_ba a.now_s a.blobs a.clock a.world

/-- `m_ab`'s direction digest (`action.move:406`): `m_ab` lends B against A, so pool B is its L and pool A its C. -/
abbrev dirAB : BoundedNat (2^256) :=
  priced_dir t0 t1 a.pool_b.val a.pool_a.val a.m_ab a.r_ab a.cfg_b a.cfg_a a.prices_ab

/-- `m_ba`'s direction digest (`action.move:407`). -/
abbrev dirBA : BoundedNat (2^256) :=
  priced_dir t1 t0 a.pool_a.val a.pool_b.val a.m_ba a.r_ba a.cfg_a a.cfg_b a.prices_ba

/-- `publics_of` as `act_pair_by!` calls it (`action.move:408-411`): both digests, this call's own arguments with
pool A as X and pool B as Y, slot 0, the pinned keeper key (`action.move:185`) and the call's `fault_root`. `.1` is
the public-input bytes, `.2.1` is `ext`. -/
abbrev publics :=
  publics_of a.dirAB a.dirBA a.st_root a.st_null a.st_leaf a.root_a a.nulls_a a.leaves_a a.encs_a a.root_b a.nulls_b
    a.leaves_b a.encs_b a.delivery a.h1 a.now_s a.blobs a.clock (0 : BoundedNat (2^256))
    _root_.essey_v4.Keeper_key.point.1 _root_.essey_v4.Keeper_key.point.2 a.fault_root (0 : BoundedNat (2^256)) a.world

/-- `publics_of`'s abort result on the same arguments. -/
abbrev publicsAborts :=
  publics_of.aborts a.dirAB a.dirBA a.st_root a.st_null a.st_leaf a.root_a a.nulls_a a.leaves_a a.encs_a a.root_b
    a.nulls_b a.leaves_b a.encs_b a.delivery a.h1 a.now_s a.blobs a.clock (0 : BoundedNat (2^256))
    _root_.essey_v4.Keeper_key.point.1 _root_.essey_v4.Keeper_key.point.2 a.fault_root (0 : BoundedNat (2^256)) a.world

/-- The keeper's outer layer `apply_by!` parses from `blobs[OUTER_SLOT]` (`action.move:455`). -/
abbrev outer : _root_.seal_.Bf_hmac_encryption.EncryptedObject :=
  (_root_.essey_v4.Outer.parse_for a.st_leaf
    (_root_.MoveVector.borrow (List (BoundedNat (2^8))) a.blobs (2 : BoundedNat (2^64))) a.world).1

/-- `apply_by!`'s writes in `act_pair_by!` (`action.move:412-415`): pool A as X, pool B as Y. -/
abbrev writes : Writes t0 t1 :=
  ⟨a.book, a.pool_a, a.pool_b, a.st_root, a.st_null, a.st_leaf, a.root_a, a.nulls_a, a.leaves_a, a.encs_a, a.root_b,
    a.nulls_b, a.leaves_b, a.encs_b, a.delivery, a.h1, a.outer, a.publics.2.1, a.world⟩

theorem publics_world : a.publics.2.2 = a.world := publics_of_world _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- L2.31, R4 and X2 for `act_pair`: a call that returns found `fault_root` in the book's fault ring
(`action.move:405`), passed `publics_of`'s checks (`action.move:408-411`), had `verify` accept the proof over
`publics` (`action.move:452`), and made the writes of `apply_by!`, each of which returned. -/
theorem ran (h : a.aborts = .NoAbort) :
    (_root_.essey_v4.State_book.is_known_fault_root a.book.val a.fault_root a.world).1 = true ∧
    a.publicsAborts = .NoAbort ∧
    _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = true ∧
    a.writes.Ran a.run := by
  have hw := publics_world a
  have hf := is_known_fault_root_world a.book.val a.fault_root a.world
  unfold aborts act_pair.aborts act_pair.aborts.cont_0 act_pair.aborts.cont_0.cont_0 at h
  simp only [Proofs.LoanAct.consume_pass_world, Proofs.LoanAct.assert_new_business_room_world,
    Proofs.LoanAct.parse_for_world] at h
  generalize hk : _root_.essey_v4.State_book.is_known_fault_root a.book.val a.fault_root a.world = k at h hf
  obtain ⟨kb, kw⟩ := k
  dsimp only at hf
  subst hf
  cases kb
  · exfalso
    revert h
    repeat' split
    all_goals simp_all
  have hp : a.publicsAborts = .NoAbort := by
    cases hc : a.publicsAborts with
    | NoAbort => rfl
    | Aborted c =>
      exfalso
      revert h
      simp only [publicsAborts] at hc
      simp only [hc]
      repeat' split
      all_goals simp_all
  simp only [hw] at h
  cases hv : _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof
  · exfalso
    revert h
    simp only [hv]
    repeat' split
    all_goals simp_all
  · simp only [hv, ↓reduceIte] at h
    cases ha : _root_.essey_v4.State_book.apply_.aborts a.book a.st_root a.st_null a.st_leaf a.delivery a.h1 a.outer
        a.publics.2.1 a.world with
    | Aborted c =>
      exfalso
      revert h
      simp only [ha]
      repeat' split
      all_goals simp_all
    | NoAbort =>
      cases hl : room_apply.aborts t0 LoanW4 a.pool_a ({ dummy_field := false } : LoanW4) a.root_a a.nulls_a
          a.leaves_a a.encs_a a.writes.applied.2.2 with
      | Aborted c =>
        exfalso
        revert h
        simp only [ha, hl]
        repeat' split
        all_goals simp_all
      | NoAbort =>
        cases hc : room_apply.aborts t1 LoanW4 a.pool_b ({ dummy_field := false } : LoanW4) a.root_b a.nulls_b
            a.leaves_b a.encs_b a.writes.roomX.2 with
        | Aborted c =>
          exfalso
          revert h
          simp only [ha, hl, hc]
          repeat' split
          all_goals simp_all
        | NoAbort =>
          refine ⟨rfl, hp, rfl, ha, hl, hc, ?_⟩
          unfold run act_pair
          simp only [Proofs.LoanAct.consume_pass_world, hk, Proofs.LoanAct.assert_new_business_room_world,
            Proofs.LoanAct.parse_for_world, hw, hv, ↓reduceIte]
          exact ⟨trivial, trivial, trivial, rfl, rfl⟩

/-- L2.31, proof gate: `act_pair` returns only if `loan_action_vk::verify` returned true on the public inputs
`publics_of` built from both markets' digests and this call's arguments, and this call's proof bytes. -/
theorem verified (h : a.aborts = .NoAbort) :
    _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = true := (ran a h).2.2.1

/-- The same gate read the other way: when `verify` refuses the proof, `act_pair` aborts. -/
theorem refused (hv : _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = false) :
    a.aborts ≠ .NoAbort := by
  intro h
  rw [verified a h] at hv
  cases hv

/-- L2.26 at `act_pair`: `now_s` is on the 15 s grid, not ahead of the clock's second, at most 120 s behind it. -/
theorem now (h : a.aborts = .NoAbort) :
    a.now_s.val % 15 = 0 ∧ a.now_s.val ≤ clockS a.clock ∧ clockS a.clock - a.now_s.val ≤ 120 :=
  (assert_now_returns_iff a.now_s a.clock).mp
    (publics_of_checks_now _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ran a h).2.1)

/-- `act_pair`'s `Spend`. -/
abbrev spend (h : a.aborts = .NoAbort) : Spend := Writes.spend (ran a h).2.2.2

end

end PairCall

/-- One call of `action::act_unpriced<C, L>` (price `P` = Pyth's `PriceInfoObject`) or
`action::act_unpriced_standin<C, L>` (`P` = the stand-in's): the arguments in the order of `action.move:194-220` and
`:232-258`, which are the same but for the price object, and the world. -/
structure UnpricedCall (t0 t1 P : Type) where
  book : Mutation _root_.essey_v4.State_book.StateBook
  pool_l : Mutation (Pool t1)
  pool_c : Mutation (Pool t0)
  m : _root_.essey_v3_market.Market.Market t0 t1
  price : P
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
  now_s : BoundedNat (2^64)
  blobs : List (List (BoundedNat (2^8)))
  clock : _root_.Clock.Clock
  world : World

namespace UnpricedCall

noncomputable section

variable {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
variable {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
variable {P : Type} (a : UnpricedCall t0 t1 P)

/-- The direction digest over the zero price (`action.move:496`). -/
abbrev hDir : BoundedNat (2^256) :=
  dir_of t0 t1 a.pool_l.val a.pool_c.val a.m a.cfg_l a.cfg_c
    (_root_.essey_v4.Digests.prices (0 : BoundedNat (2^64)) (0 : BoundedNat (2^64)) (0 : BoundedNat (2^64))
      [(0 : BoundedNat (2^64)), (0 : BoundedNat (2^64)), (0 : BoundedNat (2^64))] (0 : BoundedNat (2^8)))

/-- `publics_of` as `act_unpriced_by!` calls it (`action.move:497-500`): `NO_DIR` in the `hDirAB` slot, the zero-price
digest, this call's own arguments with pool L as X and pool C as Y, slot 0, the pinned keeper key
(`action.move:223`, `:261`) and the empty fault root. -/
abbrev publics :=
  publics_of (0 : BoundedNat (2^256)) a.hDir a.st_root a.st_null a.st_leaf a.root_l a.nulls_l a.leaves_l a.encs_l
    a.root_c a.nulls_c a.leaves_c a.encs_c a.delivery a.h1 a.now_s a.blobs a.clock (0 : BoundedNat (2^256))
    _root_.essey_v4.Keeper_key.point.1 _root_.essey_v4.Keeper_key.point.2 _root_.essey_v4.State_book.no_fault_root
    (0 : BoundedNat (2^256)) a.world

abbrev publicsAborts :=
  publics_of.aborts (0 : BoundedNat (2^256)) a.hDir a.st_root a.st_null a.st_leaf a.root_l a.nulls_l a.leaves_l
    a.encs_l a.root_c a.nulls_c a.leaves_c a.encs_c a.delivery a.h1 a.now_s a.blobs a.clock (0 : BoundedNat (2^256))
    _root_.essey_v4.Keeper_key.point.1 _root_.essey_v4.Keeper_key.point.2 _root_.essey_v4.State_book.no_fault_root
    (0 : BoundedNat (2^256)) a.world

abbrev outer : _root_.seal_.Bf_hmac_encryption.EncryptedObject :=
  (_root_.essey_v4.Outer.parse_for a.st_leaf
    (_root_.MoveVector.borrow (List (BoundedNat (2^8))) a.blobs (2 : BoundedNat (2^64))) a.world).1

/-- `apply_by!`'s writes in `act_unpriced_by!` (`action.move:501-504`): pool L as X, pool C as Y. -/
abbrev writes : Writes t1 t0 :=
  ⟨a.book, a.pool_l, a.pool_c, a.st_root, a.st_null, a.st_leaf, a.root_l, a.nulls_l, a.leaves_l, a.encs_l, a.root_c,
    a.nulls_c, a.leaves_c, a.encs_c, a.delivery, a.h1, a.outer, a.publics.2.1, a.world⟩

theorem publics_world : a.publics.2.2 = a.world := publics_of_world _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- L2.26 at either unpriced entry, from `publics_of` having returned. -/
theorem now_of (hp : a.publicsAborts = .NoAbort) :
    a.now_s.val % 15 = 0 ∧ a.now_s.val ≤ clockS a.clock ∧ clockS a.clock - a.now_s.val ≤ 120 :=
  (assert_now_returns_iff a.now_s a.clock).mp (publics_of_checks_now _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp)

end

section Pyth

noncomputable section

variable {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
variable {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
variable (a : UnpricedCall t0 t1 _root_.PythProCompatible.Price_info.PriceInfoObject)

abbrev pythAborts : _root_.Abort.AbortResult _root_.Abort.AbortCode :=
  act_unpriced.aborts t0 t1 a.book a.pool_l a.pool_c a.m a.price a.cfg_l a.cfg_c a.pass a.proof a.st_root a.st_null
    a.st_leaf a.root_l a.nulls_l a.leaves_l a.encs_l a.root_c a.nulls_c a.leaves_c a.encs_c a.delivery a.h1 a.now_s
    a.blobs a.clock a.world

abbrev pythRun :=
  act_unpriced t0 t1 a.book a.pool_l a.pool_c a.m a.price a.cfg_l a.cfg_c a.pass a.proof a.st_root a.st_null
    a.st_leaf a.root_l a.nulls_l a.leaves_l a.encs_l a.root_c a.nulls_c a.leaves_c a.encs_c a.delivery a.h1 a.now_s
    a.blobs a.clock a.world

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- L2.31, R4 and X2 for `act_unpriced`: a call that returns passed `publics_of`'s checks (`action.move:497-500`),
had `verify` accept the proof over `publics` (`action.move:452`), and made the writes of `apply_by!`, each of which
returned. -/
theorem pyth_ran (h : a.pythAborts = .NoAbort) :
    a.publicsAborts = .NoAbort ∧ _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = true ∧
    a.writes.Ran a.pythRun := by
  have hw := publics_world a
  unfold pythAborts act_unpriced.aborts act_unpriced.aborts.cont_0 at h
  simp only [assert_open_world, Proofs.LoanAct.consume_pass_world, Proofs.LoanAct.parse_for_world] at h
  have hp : a.publicsAborts = .NoAbort := by
    cases hc : a.publicsAborts with
    | NoAbort => rfl
    | Aborted c =>
      exfalso
      revert h
      simp only [publicsAborts] at hc
      simp only [hc]
      repeat' split
      all_goals simp_all
  simp only [hw] at h
  cases hv : _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof
  · exfalso
    revert h
    simp only [hv]
    repeat' split
    all_goals simp_all
  · simp only [hv, ↓reduceIte] at h
    cases ha : _root_.essey_v4.State_book.apply_.aborts a.book a.st_root a.st_null a.st_leaf a.delivery a.h1 a.outer
        a.publics.2.1 a.world with
    | Aborted c =>
      exfalso
      revert h
      simp only [ha]
      repeat' split
      all_goals simp_all
    | NoAbort =>
      cases hl : room_apply.aborts t1 LoanW4 a.pool_l ({ dummy_field := false } : LoanW4) a.root_l a.nulls_l
          a.leaves_l a.encs_l a.writes.applied.2.2 with
      | Aborted c =>
        exfalso
        revert h
        simp only [ha, hl]
        repeat' split
        all_goals simp_all
      | NoAbort =>
        cases hc : room_apply.aborts t0 LoanW4 a.pool_c ({ dummy_field := false } : LoanW4) a.root_c a.nulls_c
            a.leaves_c a.encs_c a.writes.roomX.2 with
        | Aborted c =>
          exfalso
          revert h
          simp only [ha, hl, hc]
          repeat' split
          all_goals simp_all
        | NoAbort =>
          refine ⟨hp, rfl, ha, hl, hc, ?_⟩
          unfold pythRun act_unpriced
          simp only [assert_open_world, Proofs.LoanAct.consume_pass_world, Proofs.LoanAct.parse_for_world, hw, hv,
            ↓reduceIte]
          exact ⟨trivial, trivial, trivial, rfl, rfl⟩

/-- L2.31, proof gate for `act_unpriced`. -/
theorem pyth_verified (h : a.pythAborts = .NoAbort) :
    _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = true := (pyth_ran a h).2.1

theorem pyth_refused (hv : _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = false) :
    a.pythAborts ≠ .NoAbort := by
  intro h
  rw [pyth_verified a h] at hv
  cases hv

/-- L2.26 at `act_unpriced`. -/
theorem pyth_now (h : a.pythAborts = .NoAbort) :
    a.now_s.val % 15 = 0 ∧ a.now_s.val ≤ clockS a.clock ∧ clockS a.clock - a.now_s.val ≤ 120 :=
  now_of a (pyth_ran a h).1

abbrev pythSpend (h : a.pythAborts = .NoAbort) : Spend := Writes.spend (pyth_ran a h).2.2

/-- The door at `action.move:221`: a call that returns found the Pyth feed down or `pool_c` inside its reserve for
`NEW_BUSINESS_PAIRS` (`action.move:53`, 2), on the pool and world it was called with. -/
theorem pyth_open (h : a.pythAborts = .NoAbort) :
    _root_.essey_v4.Unpriced.pyth_down t0 t1 a.m a.price a.clock = true ∨
      (_root_.essey_v4.Unpriced.in_reserve t0 a.pool_c.val 2 a.world).1 = true := by
  cases hd : _root_.essey_v4.Unpriced.pyth_down t0 t1 a.m a.price a.clock with
  | true => exact Or.inl rfl
  | false =>
  cases hr : (_root_.essey_v4.Unpriced.in_reserve t0 a.pool_c.val 2 a.world).1 with
  | true => exact Or.inr rfl
  | false =>
  exfalso
  have hclosed : _root_.essey_v4.Unpriced.assert_open.aborts t0
      (_root_.essey_v4.Unpriced.pyth_down t0 t1 a.m a.price a.clock) a.pool_c.val 2 a.world ≠ .NoAbort := fun ho => by
    rcases assert_open_open t0 _ _ _ _ ho with e | e <;> simp_all
  apply hclosed
  revert h
  unfold pythAborts act_unpriced.aborts
  cases hpd : _root_.essey_v4.Unpriced.pyth_down.aborts t0 t1 a.m a.price a.clock <;>
    cases ho : _root_.essey_v4.Unpriced.assert_open.aborts t0
      (_root_.essey_v4.Unpriced.pyth_down t0 t1 a.m a.price a.clock) a.pool_c.val 2 a.world <;>
    simp only [hpd, ho, reduceCtorEq, implies_true, imp_self]

end

end Pyth

section Standin

noncomputable section

variable {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
variable {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
variable (a : UnpricedCall t0 t1 _root_.essey_v3_oracle_local.Standin.PriceInfoObject)

abbrev standinAborts : _root_.Abort.AbortResult _root_.Abort.AbortCode :=
  act_unpriced_standin.aborts t0 t1 a.book a.pool_l a.pool_c a.m a.price a.cfg_l a.cfg_c a.pass a.proof a.st_root
    a.st_null a.st_leaf a.root_l a.nulls_l a.leaves_l a.encs_l a.root_c a.nulls_c a.leaves_c a.encs_c a.delivery a.h1
    a.now_s a.blobs a.clock a.world

abbrev standinRun :=
  act_unpriced_standin t0 t1 a.book a.pool_l a.pool_c a.m a.price a.cfg_l a.cfg_c a.pass a.proof a.st_root
    a.st_null a.st_leaf a.root_l a.nulls_l a.leaves_l a.encs_l a.root_c a.nulls_c a.leaves_c a.encs_c a.delivery a.h1
    a.now_s a.blobs a.clock a.world

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- L2.31, R4 and X2 for `act_unpriced_standin`, as `pyth_ran` for `act_unpriced`. -/
theorem standin_ran (h : a.standinAborts = .NoAbort) :
    a.publicsAborts = .NoAbort ∧ _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = true ∧
    a.writes.Ran a.standinRun := by
  have hw := publics_world a
  unfold standinAborts act_unpriced_standin.aborts act_unpriced_standin.aborts.cont_0 at h
  simp only [assert_open_world, Proofs.LoanAct.consume_pass_world, Proofs.LoanAct.parse_for_world] at h
  have hp : a.publicsAborts = .NoAbort := by
    cases hc : a.publicsAborts with
    | NoAbort => rfl
    | Aborted c =>
      exfalso
      revert h
      simp only [publicsAborts] at hc
      simp only [hc]
      repeat' split
      all_goals simp_all
  simp only [hw] at h
  cases hv : _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof
  · exfalso
    revert h
    simp only [hv]
    repeat' split
    all_goals simp_all
  · simp only [hv, ↓reduceIte] at h
    cases ha : _root_.essey_v4.State_book.apply_.aborts a.book a.st_root a.st_null a.st_leaf a.delivery a.h1 a.outer
        a.publics.2.1 a.world with
    | Aborted c =>
      exfalso
      revert h
      simp only [ha]
      repeat' split
      all_goals simp_all
    | NoAbort =>
      cases hl : room_apply.aborts t1 LoanW4 a.pool_l ({ dummy_field := false } : LoanW4) a.root_l a.nulls_l
          a.leaves_l a.encs_l a.writes.applied.2.2 with
      | Aborted c =>
        exfalso
        revert h
        simp only [ha, hl]
        repeat' split
        all_goals simp_all
      | NoAbort =>
        cases hc : room_apply.aborts t0 LoanW4 a.pool_c ({ dummy_field := false } : LoanW4) a.root_c a.nulls_c
            a.leaves_c a.encs_c a.writes.roomX.2 with
        | Aborted c =>
          exfalso
          revert h
          simp only [ha, hl, hc]
          repeat' split
          all_goals simp_all
        | NoAbort =>
          refine ⟨hp, rfl, ha, hl, hc, ?_⟩
          unfold standinRun act_unpriced_standin
          simp only [assert_open_world, Proofs.LoanAct.consume_pass_world, Proofs.LoanAct.parse_for_world, hw, hv,
            ↓reduceIte]
          exact ⟨trivial, trivial, trivial, rfl, rfl⟩

/-- L2.31, proof gate for `act_unpriced_standin`. -/
theorem standin_verified (h : a.standinAborts = .NoAbort) :
    _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = true := (standin_ran a h).2.1

theorem standin_refused (hv : _root_.essey_v4.Loan_action_vk.verify a.publics.1 a.proof = false) :
    a.standinAborts ≠ .NoAbort := by
  intro h
  rw [standin_verified a h] at hv
  cases hv

/-- L2.26 at `act_unpriced_standin`. -/
theorem standin_now (h : a.standinAborts = .NoAbort) :
    a.now_s.val % 15 = 0 ∧ a.now_s.val ≤ clockS a.clock ∧ clockS a.clock - a.now_s.val ≤ 120 :=
  now_of a (standin_ran a h).1

abbrev standinSpend (h : a.standinAborts = .NoAbort) : Spend := Writes.spend (standin_ran a h).2.2

/-- The door at `action.move:259`, as `pyth_open` with the stand-in reader's `standin_down`. -/
theorem standin_open (h : a.standinAborts = .NoAbort) :
    _root_.essey_v4.Unpriced.standin_down t0 t1 a.m a.price a.clock = true ∨
      (_root_.essey_v4.Unpriced.in_reserve t0 a.pool_c.val 2 a.world).1 = true := by
  cases hd : _root_.essey_v4.Unpriced.standin_down t0 t1 a.m a.price a.clock with
  | true => exact Or.inl rfl
  | false =>
  cases hr : (_root_.essey_v4.Unpriced.in_reserve t0 a.pool_c.val 2 a.world).1 with
  | true => exact Or.inr rfl
  | false =>
  exfalso
  have hclosed : _root_.essey_v4.Unpriced.assert_open.aborts t0
      (_root_.essey_v4.Unpriced.standin_down t0 t1 a.m a.price a.clock) a.pool_c.val 2 a.world ≠ .NoAbort := fun ho => by
    rcases assert_open_open t0 _ _ _ _ ho with e | e <;> simp_all
  apply hclosed
  revert h
  unfold standinAborts act_unpriced_standin.aborts
  cases hpd : _root_.essey_v4.Unpriced.standin_down.aborts t0 t1 a.m a.price a.clock <;>
    cases ho : _root_.essey_v4.Unpriced.assert_open.aborts t0
      (_root_.essey_v4.Unpriced.standin_down t0 t1 a.m a.price a.clock) a.pool_c.val 2 a.world <;>
    simp only [hpd, ho, reduceCtorEq, implies_true, imp_self]

end

end Standin

end UnpricedCall

end Proofs.LoanEntries
