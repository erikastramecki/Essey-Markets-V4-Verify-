import Proofs.LoanEntries

/-! P0-2: a state leaf enters the book only through a returning call of one of the four loan entries, and each of
those calls had `loan_action_vk::verify` accept its proof (`action.move:452`) before `state_book::apply` stored the
leaf. `LoanBookStep` is every way the package changes a book: the book functions of `Proofs.BookSpend.Step` other
than `apply`, changes outside the book, and the four entries. `formal/tools/check-book-step-complete.sh` holds its
constructors equal to that list on the compiled package, where `apply`'s callers are exactly the four entries. -/
namespace Proofs.LoanBook

open essey_v4.Action essey_v4_pool.Pool essey_v4.State_book Proofs.BookSpend

set_option linter.unusedSimpArgs false

/-- A record written under one leaf adds that leaf only. -/
theorem has_leaf_set_back (uid : _root_.Object.UID) (l leaf : BoundedNat (2^256)) (r : Record) (w : World)
    (h : (_root_.Dynamic_field.has LeafKey uid { leaf := l }
      (_root_.Dynamic_field.set LeafKey Record uid { leaf := leaf } r w)).1 = true) :
    l = leaf ∨ (_root_.Dynamic_field.has LeafKey uid { leaf := l } w).1 = true := by
  by_cases e : l = leaf
  · exact Or.inl e
  · right
    rw [DynamicFieldEffects.has_set_key_ne _ _ _ _ _ _ (by intro hh; cases hh; exact e rfl)] at h
    exact h

/-- A returning `apply` stores a record for its own `leaf` and for no other leaf that had none. -/
theorem apply_leaf_new (book : Mutation StateBook) (root n leaf : BoundedNat (2^256)) (d : List (BoundedNat (2^256)))
    (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject) (ext : BoundedNat (2^256))
    (w : World) (h : apply_.aborts book root n leaf d h1 o ext w = .NoAbort) (l : BoundedNat (2^256))
    (hl : Leafed (apply_ book root n leaf d h1 o ext w).2.1.val (apply_ book root n leaf d h1 o ext w).2.2 l) :
    Leafed book.val w l ∨ l = leaf := by
  obtain ⟨hid, mu, _, hins, hw⟩ := apply_effect book root n leaf d h1 o ext w h
  obtain ⟨_, hl'⟩ := insert_keeps_book mu n (hintOf book.val w) (hintless book.val n w) hins
  have h0 : (_root_.Dynamic_field.has LeafKey (apply_ book root n leaf d h1 o ext w).2.1.val.id { leaf := l }
      (apply_ book root n leaf d h1 o ext w).2.2).1 = true := hl
  rw [hid, hw] at h0
  rcases has_leaf_set_back _ _ _ _ _ h0 with e | e
  · exact Or.inr e
  · left
    rw [has_of_entries book.val.id _ hl', has_of_entries book.val.id _ (hintless_leaf book.val n w)] at e
    exact e

/-- Every way the package changes a book state: the `Step` constructors of `Proofs.BookSpend` other than `apply`,
each on a call that returns, and a returning call of each of the four entries that call `apply` (the only callers
the book gate accepts). -/
inductive LoanBookStep : BookState → BookState → Prop
  | set_retired (cap : BookAdminCap) (book : Mutation StateBook) (retired : Bool) (world : World) :
      LoanBookStep (book.val, world) ((set_retired cap book retired).val, world)
  | migrate (cap : BookAdminCap) (book : Mutation StateBook) (world : World) (h : migrate.aborts cap book = .NoAbort) :
      LoanBookStep (book.val, world) ((migrate cap book).val, world)
  | roll (book : Mutation StateBook) (world : World) (h : roll.aborts book world = .NoAbort) :
      LoanBookStep (book.val, world) ((roll book world).1.val, (roll book world).2)
  | mark_faulted (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (world : World)
      (h : mark_faulted.aborts book leaf world = .NoAbort) :
      LoanBookStep (book.val, world) ((mark_faulted book leaf world).1.val, (mark_faulted book leaf world).2)
  | imt_hint (book : Mutation StateBook) (low : BoundedNat (2^64)) (world : World)
      (h : imt_hint.aborts book low world = .NoAbort) :
      LoanBookStep (book.val, world) ((imt_hint book low world).1.val, (imt_hint book low world).2)
  | outside (b : StateBook) (w w' : World) (h : SameBook w w') : LoanBookStep (b, w) (b, w')
  | act {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
      {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
      (c : Proofs.LoanAct.Call t0 t1) (h : c.aborts = .NoAbort) :
      LoanBookStep (c.book.val, c.world) (c.run.1.val, c.run.2.2.2)
  | act_pair {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
      {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
      (c : Proofs.LoanEntries.PairCall t0 t1) (h : c.aborts = .NoAbort) :
      LoanBookStep (c.book.val, c.world) (c.run.1.val, c.run.2.2.2)
  | act_unpriced {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
      {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
      (c : Proofs.LoanEntries.UnpricedCall t0 t1 _root_.PythProCompatible.Price_info.PriceInfoObject)
      (h : c.pythAborts = .NoAbort) :
      LoanBookStep (c.book.val, c.world) (c.pythRun.1.val, c.pythRun.2.2.2)
  | act_unpriced_standin {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
      {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
      (c : Proofs.LoanEntries.UnpricedCall t0 t1 _root_.essey_v3_oracle_local.Standin.PriceInfoObject)
      (h : c.standinAborts = .NoAbort) :
      LoanBookStep (c.book.val, c.world) (c.standinRun.1.val, c.standinRun.2.2.2)

/-- Any finite sequence of package steps. -/
inductive LoanBookSteps : BookState → BookState → Prop
  | refl (a : BookState) : LoanBookSteps a a
  | tail {a b c : BookState} : LoanBookSteps a b → LoanBookStep b c → LoanBookSteps a c

/-- The step from `a` to `b` is a returning call of one of the four entries whose proof `loan_action_vk::verify`
accepted, on the public inputs built from that call's arguments, and `l` is the call's `st_leaf`. -/
inductive ProvedInsert : BookState → BookState → BoundedNat (2^256) → Prop
  | act {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
      {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
      (c : Proofs.LoanAct.Call t0 t1) (h : c.aborts = .NoAbort)
      (hv : _root_.essey_v4.Loan_action_vk.verify c.publics.1 c.proof = true) :
      ProvedInsert (c.book.val, c.world) (c.run.1.val, c.run.2.2.2) c.st_leaf
  | act_pair {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
      {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
      (c : Proofs.LoanEntries.PairCall t0 t1) (h : c.aborts = .NoAbort)
      (hv : _root_.essey_v4.Loan_action_vk.verify c.publics.1 c.proof = true) :
      ProvedInsert (c.book.val, c.world) (c.run.1.val, c.run.2.2.2) c.st_leaf
  | act_unpriced {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
      {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
      (c : Proofs.LoanEntries.UnpricedCall t0 t1 _root_.PythProCompatible.Price_info.PriceInfoObject)
      (h : c.pythAborts = .NoAbort) (hv : _root_.essey_v4.Loan_action_vk.verify c.publics.1 c.proof = true) :
      ProvedInsert (c.book.val, c.world) (c.pythRun.1.val, c.pythRun.2.2.2) c.st_leaf
  | act_unpriced_standin {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
      {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
      (c : Proofs.LoanEntries.UnpricedCall t0 t1 _root_.essey_v3_oracle_local.Standin.PriceInfoObject)
      (h : c.standinAborts = .NoAbort) (hv : _root_.essey_v4.Loan_action_vk.verify c.publics.1 c.proof = true) :
      ProvedInsert (c.book.val, c.world) (c.standinRun.1.val, c.standinRun.2.2.2) c.st_leaf

set_option maxHeartbeats 4000000 in
/-- The writes of `apply_by!` add a record for the call's `st_leaf` and for no other leaf. -/
theorem writes_leaf_new {tx : Type} [DecidableEq tx] [Inhabited tx] [HasCode _root_.TyCode tx]
    {ty : Type} [DecidableEq ty] [Inhabited ty] [HasCode _root_.TyCode ty] {x : Proofs.LoanEntries.Writes tx ty}
    {r : Mutation StateBook × Mutation (_root_.essey_v4_pool.Pool.Pool tx) × Mutation (_root_.essey_v4_pool.Pool.Pool ty) ×
      World} (h : x.Ran r) (l : BoundedNat (2^256)) (hl : Leafed r.1.val r.2.2.2 l) :
    Leafed x.book.val x.world l ∨ l = x.st_leaf := by
  obtain ⟨ha, hpl, hpc, hb, _, _, hwe⟩ := h
  obtain ⟨_, _, _, sl⟩ := Proofs.LoanAct.room_apply_frame tx LoanW4 x.pool_x _ x.root_x x.nulls_x
    x.leaves_x x.encs_x _ hpl
  obtain ⟨_, _, _, sc⟩ := Proofs.LoanAct.room_apply_frame ty LoanW4 x.pool_y _ x.root_y x.nulls_y
    x.leaves_y x.encs_y _ hpc
  have same : SameBook x.applied.2.2 r.2.2.2 := sameBook_trans (sameBook_trans sl sc) hwe
  rw [hb] at hl
  exact apply_leaf_new _ _ _ _ _ _ _ _ _ ha l ((leafed_of_same rfl same.2 l).mp hl)

set_option maxHeartbeats 4000000 in
/-- `act` adds a record for its `st_leaf` and for no other leaf. -/
theorem act_leaf_new {t0 : Type} [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    {t1 : Type} [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1] (c : Proofs.LoanAct.Call t0 t1)
    (h : c.aborts = .NoAbort) (l : BoundedNat (2^256)) (hl : Leafed c.run.1.val c.run.2.2.2 l) :
    Leafed c.book.val c.world l ∨ l = c.st_leaf := by
  obtain ⟨_, ha, hpl, hpc⟩ := Proofs.LoanAct.Call.noabort c h
  obtain ⟨hb, _, _, e, hwe⟩ := Proofs.LoanAct.Call.run_eq c h
  obtain ⟨_, _, _, sl⟩ := Proofs.LoanAct.room_apply_frame t1 LoanW4 c.pool_l _ c.root_l c.nulls_l
    c.leaves_l c.encs_l _ hpl
  obtain ⟨_, _, _, sc⟩ := Proofs.LoanAct.room_apply_frame t0 LoanW4 c.pool_c _ c.root_c c.nulls_c
    c.leaves_c c.encs_c _ hpc
  have same : SameBook c.applied.2.2 c.run.2.2.2 := by
    rw [hwe]
    exact sameBook_trans sl sc
  rw [hb] at hl
  exact apply_leaf_new _ _ _ _ _ _ _ _ _ ha l ((leafed_of_same rfl same.2 l).mp hl)

/-- A returning `mark_faulted` adds no leaf record: it rewrites the record of a leaf that has one. -/
theorem mark_faulted_leaf_back (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World)
    (h : mark_faulted.aborts book leaf w = .NoAbort) (l : BoundedNat (2^256))
    (hl : Leafed (mark_faulted book leaf w).1.val (mark_faulted book leaf w).2 l) : Leafed book.val w l := by
  have hr := mark_faulted_noabort book leaf w h
  have hb : (_root_.Dynamic_field.has LeafKey book.val.id { leaf := leaf } w).1 = true := by
    cases hw : (_root_.Dynamic_field.has_with_type LeafKey Record book.val.id { leaf := leaf } w).1
    · exfalso
      revert h
      unfold mark_faulted.aborts mark_faulted.aborts.cont_0
      cases check_version.aborts book.val <;>
        simp [hr, _root_.Dynamic_field.borrow.aborts, hw, Prover.Mutation.Mutation.val_borrowField]
    · exact DynamicFieldEffects.has_of_has_with_type _ _ _ hw
  have hid := (mark_faulted_effect book leaf w h).1
  have h0 : (_root_.Dynamic_field.has LeafKey (mark_faulted book leaf w).1.val.id { leaf := l }
      (mark_faulted book leaf w).2).1 = true := hl
  rw [hid] at h0
  show (_root_.Dynamic_field.has LeafKey book.val.id { leaf := l } w).1 = true
  unfold mark_faulted at h0
  simp [hr, new_world] at h0
  split at h0 <;> simp [has_leaf_set_fault] at h0 <;>
    rcases has_leaf_set_back _ _ _ _ _ h0 with e | e <;> first | exact e | (subst e; exact hb)

/-- One package step adds a leaf record only as a proved insert: a returning entry call whose proof `verify`
accepted, storing its own `st_leaf`. -/
theorem step_leaf_back {a b : BookState} (h : LoanBookStep a b) (l : BoundedNat (2^256)) (hl : Leafed b.1 b.2 l) :
    Leafed a.1 a.2 l ∨ ProvedInsert a b l := by
  cases h with
  | set_retired cap book retired world =>
    exact Or.inl ((leafed_of_same (set_retired_id cap book retired) (sameBook_refl world).2 l).mp hl)
  | migrate cap book world h =>
    exact Or.inl ((leafed_of_same (migrate_id cap book h) (sameBook_refl world).2 l).mp hl)
  | roll book world h =>
    obtain ⟨_, hid, hs⟩ := roll_noabort book world h
    exact Or.inl ((leafed_of_same hid hs.2 l).mp hl)
  | mark_faulted book leaf world h => exact Or.inl (mark_faulted_leaf_back book leaf world h l hl)
  | imt_hint book low world _ =>
    exact Or.inl ((leafed_of_same (congrArg StateBook.id (imt_hint_eq book low world).1)
      (imt_hint_same book low world).2 l).mp hl)
  | outside b w w' hs => exact Or.inl ((leafed_of_same rfl hs.2 l).mp hl)
  | act c h =>
    rcases act_leaf_new c h l hl with e | e
    · exact Or.inl e
    · subst e
      exact Or.inr (ProvedInsert.act c h (Proofs.LoanAct.Call.verified c h))
  | act_pair c h =>
    rcases writes_leaf_new (Proofs.LoanEntries.PairCall.ran c h).2.2.2 l hl with e | e
    · exact Or.inl e
    · subst e
      exact Or.inr (ProvedInsert.act_pair c h (Proofs.LoanEntries.PairCall.verified c h))
  | act_unpriced c h =>
    rcases writes_leaf_new (Proofs.LoanEntries.UnpricedCall.pyth_ran c h).2.2 l hl with e | e
    · exact Or.inl e
    · subst e
      exact Or.inr (ProvedInsert.act_unpriced c h (Proofs.LoanEntries.UnpricedCall.pyth_verified c h))
  | act_unpriced_standin c h =>
    rcases writes_leaf_new (Proofs.LoanEntries.UnpricedCall.standin_ran c h).2.2 l hl with e | e
    · exact Or.inl e
    · subst e
      exact Or.inr (ProvedInsert.act_unpriced_standin c h (Proofs.LoanEntries.UnpricedCall.standin_verified c h))

/-- P0-2: over any sequence of package steps, a leaf with a record at the end either had one at the start or was
stored by a proved insert inside the sequence: a returning call of `act`, `act_pair`, `act_unpriced` or
`act_unpriced_standin` whose proof `loan_action_vk::verify` accepted, with that leaf as its `st_leaf`. -/
theorem state_leaf_requires_groth16_proof {a b : BookState} (hs : LoanBookSteps a b) (l : BoundedNat (2^256))
    (hl : Leafed b.1 b.2 l) :
    Leafed a.1 a.2 l ∨ ∃ c d, LoanBookSteps a c ∧ ProvedInsert c d l ∧ LoanBookSteps d b := by
  induction hs with
  | refl => exact Or.inl hl
  | tail hab hbc ih =>
    rcases step_leaf_back hbc l hl with e | e
    · rcases ih e with e' | ⟨c, d, hac, hp, hdb⟩
      · exact Or.inl e'
      · exact Or.inr ⟨c, d, hac, hp, LoanBookSteps.tail hdb hbc⟩
    · exact Or.inr ⟨_, _, hab, e, LoanBookSteps.refl _⟩

/-- From a book with no leaf records, every leaf with a record was stored by a proved insert. -/
theorem fresh_book_leaf_proved {a b : BookState} (hs : LoanBookSteps a b) (h0 : ∀ l, ¬ Leafed a.1 a.2 l)
    (l : BoundedNat (2^256)) (hl : Leafed b.1 b.2 l) : ∃ c d, LoanBookSteps a c ∧ ProvedInsert c d l ∧ LoanBookSteps d b :=
  (state_leaf_requires_groth16_proof hs l hl).resolve_left (h0 l)

/-- A proved insert carries its accepted proof, and its leaf is new there: no record before, a record after. -/
theorem ProvedInsert.fresh {a b : BookState} {l : BoundedNat (2^256)} (h : ProvedInsert a b l) :
    ¬ Leafed a.1 a.2 l ∧ Leafed b.1 b.2 l := by
  cases h with
  | act c h _ =>
    obtain ⟨_, hl0, _, hl1, _⟩ := Proofs.LoanAct.Call.book_effect c h
    exact ⟨hl0, hl1⟩
  | act_pair c h _ =>
    obtain ⟨_, hl0, _, hl1, _⟩ := Proofs.LoanEntries.Writes.book_effect (Proofs.LoanEntries.PairCall.ran c h).2.2.2
    exact ⟨hl0, hl1⟩
  | act_unpriced c h _ =>
    obtain ⟨_, hl0, _, hl1, _⟩ := Proofs.LoanEntries.Writes.book_effect (Proofs.LoanEntries.UnpricedCall.pyth_ran c h).2.2
    exact ⟨hl0, hl1⟩
  | act_unpriced_standin c h _ =>
    obtain ⟨_, hl0, _, hl1, _⟩ :=
      Proofs.LoanEntries.Writes.book_effect (Proofs.LoanEntries.UnpricedCall.standin_ran c h).2.2
    exact ⟨hl0, hl1⟩

/-- Every package step is a sequence of book steps, so the spend-once theorems of `Proofs.BookSpend` cover every
package sequence. -/
theorem LoanBookStep.steps {a b : BookState} (h : LoanBookStep a b) : Steps a b := by
  cases h with
  | set_retired cap book retired world => exact Steps.tail (Steps.refl _) (Step.set_retired cap book retired world)
  | migrate cap book world h => exact Steps.tail (Steps.refl _) (Step.migrate cap book world h)
  | roll book world h => exact Steps.tail (Steps.refl _) (Step.roll book world h)
  | mark_faulted book leaf world h => exact Steps.tail (Steps.refl _) (Step.mark_faulted book leaf world h)
  | imt_hint book low world h => exact Steps.tail (Steps.refl _) (Step.imt_hint book low world h)
  | outside b w w' h => exact Steps.tail (Steps.refl _) (Step.outside b w w' h)
  | act c h => exact Proofs.LoanAct.Call.steps c h
  | act_pair c h => exact Proofs.LoanEntries.Writes.steps (Proofs.LoanEntries.PairCall.ran c h).2.2.2
  | act_unpriced c h => exact Proofs.LoanEntries.Writes.steps (Proofs.LoanEntries.UnpricedCall.pyth_ran c h).2.2
  | act_unpriced_standin c h =>
    exact Proofs.LoanEntries.Writes.steps (Proofs.LoanEntries.UnpricedCall.standin_ran c h).2.2

theorem steps_append {a b c : BookState} (h1 : Steps a b) (h2 : Steps b c) : Steps a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact Steps.tail ih hs

theorem LoanBookSteps.steps {a b : BookState} (h : LoanBookSteps a b) : Steps a b := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hs ih => exact steps_append ih hs.steps

end Proofs.LoanBook
