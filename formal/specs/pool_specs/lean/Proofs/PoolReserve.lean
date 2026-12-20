import essey_v4_pool.Pool
import Proofs.PoolFrame
import Proofs.PoolSpend
import Proofs.PoolConserve

/-! The reservation book of `pool.move` over call sequences (L1.24): `reserved_pairs` is the sum of the per-room
entries of `room_reserved`, and `room_for` compares natural numbers (its u128 arithmetic does not wrap). -/
namespace Proofs.PoolReserve

open essey_v4_pool.Pool Proofs.PoolFrame Proofs.PoolSpend Proofs.PoolConserve

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

abbrev Entry := _root_.Object.ID × BoundedNat (2^64)

/-- Ghost sum of `room_reserved`: the pairs of every entry. -/
def sumPairs : List Entry → Nat
  | [] => 0
  | e :: l => e.2.val + sumPairs l

/-- The first entry of room `k`: what `table::borrow` reads (`find_look`). -/
def look (k : _root_.Object.ID) : List Entry → Option Entry
  | [] => none
  | e :: l => if e.1 = k then some e else look k l

/-- No room has two entries. -/
def Distinct : List Entry → Prop
  | [] => True
  | e :: l => look e.1 l = none ∧ Distinct l

/-- What `table::borrow_mut` followed by a write does to the entries (`Table.set`, `map_set`). -/
def setPairs (k : _root_.Object.ID) (v : BoundedNat (2^64)) : List Entry → List Entry
  | [] => []
  | e :: l => (if e.1 = k then (e.1, v) else e) :: setPairs k v l

theorem find_look (k : _root_.Object.ID) (l : List Entry) : l.find? (fun x => x.1 == k) = look k l := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : x.1 = k <;> simp [look, h, ih]

theorem map_set (k : _root_.Object.ID) (v : BoundedNat (2^64)) (l : List Entry) :
    l.map (fun kv => if kv.1 == k then (kv.1, v) else kv) = setPairs k v l := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : x.1 = k <;> simp [setPairs, h] <;> simpa using ih

theorem sum_append (l : List Entry) (e : Entry) : sumPairs (l ++ [e]) = sumPairs l + e.2.val := by
  induction l with
  | nil => simp [sumPairs]
  | cons x xs ih =>
    simp only [List.cons_append, sumPairs, ih]
    omega

theorem look_append (k : _root_.Object.ID) (l : List Entry) (e : Entry) (h : look k l = none) (hk : e.1 ≠ k) :
    look k (l ++ [e]) = none := by
  induction l with
  | nil => simp [look, hk]
  | cons x xs ih =>
    by_cases hx : x.1 = k
    · simp [look, hx] at h
    · simp only [look, hx, ↓reduceIte] at h
      simp [look, hx, ih h]

theorem distinct_append (l : List Entry) (e : Entry) (hd : Distinct l) (hf : look e.1 l = none) :
    Distinct (l ++ [e]) := by
  induction l with
  | nil => simp [Distinct, look]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := hd
    by_cases hxe : x.1 = e.1
    · simp [look, hxe] at hf
    · simp only [look, hxe, ↓reduceIte] at hf
      exact ⟨look_append x.1 xs e hx (fun he => hxe he.symm), ih hxs hf⟩

theorem set_absent (k : _root_.Object.ID) (v : BoundedNat (2^64)) (l : List Entry) (h : look k l = none) :
    setPairs k v l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = k
    · simp [look, hx] at h
    · simp only [look, hx, ↓reduceIte] at h
      simp [setPairs, hx, ih h]

theorem set_look_none (k k' : _root_.Object.ID) (v : BoundedNat (2^64)) (l : List Entry) (h : look k' l = none) :
    look k' (setPairs k v l) = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = k'
    · simp [look, hx] at h
    · simp only [look, hx, ↓reduceIte] at h
      by_cases hk : x.1 = k <;> simp [setPairs, look, hk, hx, ih h]
      exact fun hkk => hx (hk.trans hkk)

theorem set_distinct (k : _root_.Object.ID) (v : BoundedNat (2^64)) (l : List Entry) (hd : Distinct l) :
    Distinct (setPairs k v l) := by
  induction l with
  | nil => exact hd
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := hd
    have h1 := set_look_none k x.1 v xs hx
    by_cases hk : x.1 = k
    · subst hk
      simp only [setPairs, ↓reduceIte]
      exact ⟨h1, ih hxs⟩
    · simp only [setPairs, hk, ↓reduceIte]
      exact ⟨h1, ih hxs⟩

/-- Writing `v` over the one entry of room `k` moves the sum by the difference. -/
theorem set_sum (k : _root_.Object.ID) (v : BoundedNat (2^64)) (l : List Entry) (e : Entry) (hd : Distinct l)
    (hf : look k l = some e) : sumPairs (setPairs k v l) + e.2.val = sumPairs l + v.val := by
  induction l with
  | nil => simp [look] at hf
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := hd
    by_cases hk : x.1 = k
    · have he : x = e := by simpa [look, hk] using hf
      have hab := set_absent k v xs (by rw [← hk]; exact hx)
      subst he
      simp only [setPairs, hk, ↓reduceIte, hab, sumPairs]
      omega
    · simp only [look, hk, ↓reduceIte] at hf
      have := ih hxs hf
      simp only [setPairs, hk, ↓reduceIte, sumPairs]
      omega

/-- One room's reservation is at most the total. -/
theorem look_le_sum (k : _root_.Object.ID) (l : List Entry) (e : Entry) (hf : look k l = some e) :
    e.2.val ≤ sumPairs l := by
  induction l with
  | nil => simp [look] at hf
  | cons x xs ih =>
    by_cases hk : x.1 = k
    · have he : x = e := by simpa [look, hk] using hf
      subst he
      simp only [sumPairs]
      omega
    · simp only [look, hk, ↓reduceIte] at hf
      have := ih hf
      simp only [sumPairs]
      omega

/-- L1.24, the book: one entry per room, and `reserved_pairs` is the sum of the entries. -/
def Balanced (p : Pool t) : Prop :=
  Distinct p.room_reserved.dynamic_fields ∧ sumPairs p.room_reserved.dynamic_fields = p.reserved_pairs.val

abbrev Rooms := _root_.Table.Table _root_.Object.ID (BoundedNat (2^64))

theorem add_fields (r : Rooms) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    (_root_.Table.add _root_.Object.ID (BoundedNat (2^64)) r room pairs).dynamic_fields =
      r.dynamic_fields ++ [(room, pairs)] := rfl

theorem set_fields (r : Rooms) (room : _root_.Object.ID) (v : BoundedNat (2^64)) :
    (_root_.Table.set _root_.Object.ID (BoundedNat (2^64)) r room v).dynamic_fields =
      setPairs room v r.dynamic_fields := map_set room v r.dynamic_fields

theorem contains_look (r : Rooms) (room : _root_.Object.ID) :
    _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) r room = (look room r.dynamic_fields).isSome := by
  unfold _root_.Table.contains
  rw [find_look]

theorem borrow_look (r : Rooms) (room : _root_.Object.ID) (e : Entry) (h : look room r.dynamic_fields = some e) :
    _root_.Table.borrow _root_.Object.ID (BoundedNat (2^64)) r room = e.2 := by
  unfold _root_.Table.borrow
  rw [find_look, h]

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
theorem balanced_of_booked {a b : Pool t} (h : Booked t a b) (hB : Balanced t a) : Balanced t b := by
  obtain ⟨hp, hr⟩ := h
  unfold Balanced
  rw [hp, hr]
  exact hB

/-- `credit_reserved` on a call that returns: the book stays balanced and the total rises by `pairs`. -/
theorem credit_reserved_balanced (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
    (h : credit_reserved.aborts t p room pairs = .NoAbort) (hB : Balanced t p.val) :
    Balanced t (credit_reserved t p room pairs).val ∧
    (credit_reserved t p room pairs).val.reserved_pairs.val = p.val.reserved_pairs.val + pairs.val := by
  obtain ⟨hd, hs⟩ := hB
  unfold credit_reserved.aborts at h
  simp only [_root_.Table.contains_aborts_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  cases hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) p.val.room_reserved room
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, h⟩ := ar_unless h
    unfold credit_reserved.aborts.cont_0 at h
    have hadd : p.val.reserved_pairs.val + pairs.val < 2^64 := by
      simpa using (bn_add_aborts_eq_false_iff _ _).mp (ar_unless h).1
    have hl : look room p.val.room_reserved.dynamic_fields = none := by
      rw [contains_look] at hc
      cases hlk : look room p.val.room_reserved.dynamic_fields with
      | none => rfl
      | some e => simp [hlk] at hc
    unfold Balanced credit_reserved
    simp [hc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [add_fields]
      exact distinct_append _ _ hd hl
    · rw [add_fields, sum_append, bn_add_val_of_lt _ _ hadd, hs]
    · exact bn_add_val_of_lt _ _ hadd
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, h⟩ := ar_unless h
    obtain ⟨hovr, h⟩ := ar_unless h
    unfold credit_reserved.aborts.cont_0 at h
    have hadd : p.val.reserved_pairs.val + pairs.val < 2^64 := by
      simpa using (bn_add_aborts_eq_false_iff _ _).mp (ar_unless h).1
    have hov : (_root_.Table.borrow _root_.Object.ID (BoundedNat (2^64)) p.val.room_reserved room).val +
        pairs.val < 2^64 := by
      simpa using (bn_add_aborts_eq_false_iff _ _).mp hovr
    rw [contains_look] at hc
    cases hlk : look room p.val.room_reserved.dynamic_fields with
    | none => simp [hlk] at hc
    | some e =>
      have hb := borrow_look p.val.room_reserved room e hlk
      rw [hb] at hov
      have hsum := set_sum room (BoundedNat.add e.2 pairs) _ e hd hlk
      have hv := bn_add_val_of_lt e.2 pairs hov
      have hc' : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) p.val.room_reserved room = true := by
        rw [contains_look, hlk]
        rfl
      unfold Balanced credit_reserved
      simp [hc']
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [set_fields]
        exact set_distinct _ _ _ hd
      · rw [set_fields, hb, bn_add_val_of_lt _ _ hadd]
        omega
      · exact bn_add_val_of_lt _ _ hadd

/-- `debit_reserved` on a call that returns: the book stays balanced and the total falls by `pairs`. -/
theorem debit_reserved_balanced (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
    (h : debit_reserved.aborts t p room pairs = .NoAbort) (hB : Balanced t p.val) :
    Balanced t (debit_reserved t p room pairs).val ∧
    (debit_reserved t p room pairs).val.reserved_pairs.val + pairs.val = p.val.reserved_pairs.val := by
  cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64))
  · obtain ⟨hd, hs⟩ := hB
    unfold debit_reserved.aborts at h
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    unfold debit_reserved.aborts.cont_0 at h
    obtain ⟨hbm, h⟩ := ar_unless h
    obtain ⟨hsub, h⟩ := ar_unless h
    obtain ⟨hsub2, h⟩ := ar_unless h
    simp at hbm hsub hsub2
    have hle := (bn_sub_aborts_eq_false_iff_le _ _).mp hsub
    have hle2 := (bn_sub_aborts_eq_false_iff_le _ _).mp hsub2
    cases hlk : look room p.val.room_reserved.dynamic_fields with
    | none =>
      unfold _root_.Table.borrow_mut.aborts at hbm
      rw [find_look, hlk] at hbm
      simp at hbm
    | some e =>
      have hb := borrow_look p.val.room_reserved room e hlk
      rw [hb] at hle
      have hsum := set_sum room (BoundedNat.sub e.2 pairs) _ e hd hlk
      have h1 : (BoundedNat.sub e.2 pairs).val = e.2.val - pairs.val := rfl
      have h2 : (BoundedNat.sub p.val.reserved_pairs pairs).val = p.val.reserved_pairs.val - pairs.val := rfl
      unfold Balanced debit_reserved
      simp [hz]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [set_fields]
        exact set_distinct _ _ _ hd
      · rw [set_fields, hb, h2]
        omega
      · rw [h2]
        omega
  · have hv : pairs.val = (0 : BoundedNat (2^64)).val := by
      simpa [BoundedNat.eq] using hz
    have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
    unfold debit_reserved
    simp only [hz, ↓reduceIte]
    exact ⟨hB, by omega⟩

/-- The total alone, with no assumption on the book. -/
theorem credit_reserved_total (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
    (h : credit_reserved.aborts t p room pairs = .NoAbort) :
    (credit_reserved t p room pairs).val.reserved_pairs.val = p.val.reserved_pairs.val + pairs.val := by
  unfold credit_reserved.aborts at h
  simp only [_root_.Table.contains_aborts_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  cases hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) p.val.room_reserved room
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, h⟩ := ar_unless h
    unfold credit_reserved.aborts.cont_0 at h
    have hadd : p.val.reserved_pairs.val + pairs.val < 2^64 := by
      simpa using (bn_add_aborts_eq_false_iff _ _).mp (ar_unless h).1
    unfold credit_reserved
    simp [hc]
    exact bn_add_val_of_lt _ _ hadd
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, h⟩ := ar_unless h
    obtain ⟨_, h⟩ := ar_unless h
    unfold credit_reserved.aborts.cont_0 at h
    have hadd : p.val.reserved_pairs.val + pairs.val < 2^64 := by
      simpa using (bn_add_aborts_eq_false_iff _ _).mp (ar_unless h).1
    unfold credit_reserved
    simp [hc]
    exact bn_add_val_of_lt _ _ hadd

theorem debit_reserved_total (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
    (h : debit_reserved.aborts t p room pairs = .NoAbort) :
    (debit_reserved t p room pairs).val.reserved_pairs.val + pairs.val = p.val.reserved_pairs.val := by
  cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64))
  · unfold debit_reserved.aborts at h
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    unfold debit_reserved.aborts.cont_0 at h
    obtain ⟨_, h⟩ := ar_unless h
    obtain ⟨_, h⟩ := ar_unless h
    obtain ⟨hsub2, h⟩ := ar_unless h
    simp at hsub2
    have hle2 := (bn_sub_aborts_eq_false_iff_le _ _).mp hsub2
    have h2 : (BoundedNat.sub p.val.reserved_pairs pairs).val = p.val.reserved_pairs.val - pairs.val := rfl
    unfold debit_reserved
    simp [hz]
    rw [h2]
    omega
  · have hv : pairs.val = (0 : BoundedNat (2^64)).val := by
      simpa [BoundedNat.eq] using hz
    have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
    unfold debit_reserved
    simp only [hz, ↓reduceIte]
    omega

/-- `room_reserve` raises the total by exactly `pairs`. -/
theorem room_reserve_total (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (world : World) (h : room_reserve.aborts t w p x room pairs world = .NoAbort) :
    (room_reserve t w p x room pairs world).1.val.reserved_pairs.val = p.val.reserved_pairs.val + pairs.val := by
  unfold room_reserve.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  have hroom : (room_for t p.val (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert pairs) : BoundedU128)) (0 : BoundedNat (2^128)) true world).1 = true := (ar_if h).1
  have hcr : credit_reserved.aborts t p room pairs = .NoAbort := (ar_if h).2
  unfold room_reserve
  simp only [room_for_world, hroom, ↓reduceIte]
  exact credit_reserved_total t p room pairs hcr

/-- `room_release` lowers the total by exactly `pairs`. -/
theorem room_release_total (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (h : room_release.aborts t w p x room pairs = .NoAbort) :
    (room_release t w p x room pairs).val.reserved_pairs.val + pairs.val = p.val.reserved_pairs.val := by
  unfold room_release.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hge, h⟩ := ar_if h
  unfold room_release
  simp only [hge, ↓reduceIte]
  cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64))
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact debit_reserved_total t p room pairs h
  · have hv : pairs.val = (0 : BoundedNat (2^64)).val := by
      simpa [BoundedNat.eq] using hz
    have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
    simp only [↓reduceIte]
    omega

theorem room_reserve_balanced (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (world : World) (h : room_reserve.aborts t w p x room pairs world = .NoAbort)
    (hB : Balanced t p.val) : Balanced t (room_reserve t w p x room pairs world).1.val := by
  unfold room_reserve.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  have hroom : (room_for t p.val (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert pairs) : BoundedU128)) (0 : BoundedNat (2^128)) true world).1 = true := (ar_if h).1
  have hcr : credit_reserved.aborts t p room pairs = .NoAbort := (ar_if h).2
  unfold room_reserve
  simp only [room_for_world, hroom, ↓reduceIte]
  exact (credit_reserved_balanced t p room pairs hcr hB).1

theorem room_release_balanced (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (h : room_release.aborts t w p x room pairs = .NoAbort)
    (hB : Balanced t p.val) : Balanced t (room_release t w p x room pairs).val := by
  unfold room_release.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hge, h⟩ := ar_if h
  unfold room_release
  simp only [hge, ↓reduceIte]
  cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64))
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact (debit_reserved_balanced t p room pairs h hB).1
  · simp only [↓reduceIte]
    exact hB

theorem room_lock_spend_balanced (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (root n0 n1 change fee_note : BoundedNat (2^256)) (enc_change enc_fee : List (BoundedNat (2^8)))
    (world : World)
    (h : room_lock_spend.aborts t w p x room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort)
    (hB : Balanced t p.val) :
    Balanced t (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val := by
  unfold room_lock_spend.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hil, hcr⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ hil
  unfold room_lock_spend
  simp only [room_for_world, hroom, ↓reduceIte]
  exact (credit_reserved_balanced t _ room _ hcr (balanced_of_booked t (same_trans t
    (mark_spent_same t p root n0 n1 _) (insert_leaves_same t _ _ _ _ hv (leaves_ok_even _ _ hlo))).2 hB)).1

theorem room_insert_balanced (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (from_reserved : BoundedNat (2^64))
    (world : World) (h : room_insert.aborts t w p x room leaves encs from_reserved world = .NoAbort)
    (hB : Balanced t p.val) :
    Balanced t (room_insert t w p x room leaves encs from_reserved world).1.val := by
  unfold room_insert.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hres, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hil, hdb⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ hil
  unfold room_insert
  simp only [hres, room_for_world, hroom, ↓reduceIte]
  exact (debit_reserved_balanced t _ room _ hdb (balanced_of_booked t
    (insert_leaves_same t _ leaves encs _ hv (leaves_ok_even leaves encs hlo)).2 hB)).1

theorem room_heartbeat_balanced (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_heartbeat.aborts t w p x room leaves encs world = .NoAbort) (hB : Balanced t p.val) :
    Balanced t (room_heartbeat t w p x room leaves encs world).1.val := by
  unfold room_heartbeat.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨hl2, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hge, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hdb, h⟩ := ar_bind h
  obtain ⟨hil, hcr⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ hil
  unfold room_heartbeat
  simp only [hl2, hge, room_for_world, hroom, ↓reduceIte]
  exact (credit_reserved_balanced t _ room _ hcr (balanced_of_booked t
    (insert_leaves_same t _ leaves encs _ hv (leaves_ok_even leaves encs hlo)).2
    (debit_reserved_balanced t p room _ hdb hB).1)).1

/-- L1.24, one call: every function that takes `&mut Pool` keeps the book balanced. -/
theorem step_balanced {a b : Pool t} {w w' : World} (h : Step t a w b w') (hB : Balanced t a) : Balanced t b := by
  cases h
  · exact balanced_of_booked t (allow_room_same t _ _ _).2 hB
  · exact balanced_of_booked t (deny_room_same t _ _ _).2 hB
  · exact balanced_of_booked t (migrate_same t _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (set_faucet_grant_same t _ _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (set_edge_fee_cfg_same t _ _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (set_mode_same t _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (fund_faucet_ledger t _ _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (take_faucet_ledger t _ _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (pin_vk_same t _ _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (deposit_ledger t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (faucet_grant_ledger t _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (transfer_ledger t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (transfer2_ledger t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (withdraw_ledger t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).2 hB
  · exact room_lock_spend_balanced t _ _ _ _ _ _ _ _ _ _ _ _ (by assumption) hB
  · exact balanced_of_booked t (room_spend_same t _ _ _ _ _ _ _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (room_apply_same t _ _ _ _ _ _ _ _ (by assumption)).2 hB
  · exact room_insert_balanced t _ _ _ _ _ _ _ _ (by assumption) hB
  · exact room_heartbeat_balanced t _ _ _ _ _ _ _ (by assumption) hB
  · exact room_reserve_balanced t _ _ _ _ _ _ (by assumption) hB
  · exact room_release_balanced t _ _ _ _ _ (by assumption) hB
  · exact balanced_of_booked t (room_pay_relayer_ledger t _ _ _ _ _ _ _ _ (by assumption)).2 hB
  · exact balanced_of_booked t (roll_tree_same t _ _ (by assumption)).2 hB

/-- L1.24 over call sequences: from a balanced book, `reserved_pairs` is the sum of the `room_reserved` entries
after any calls. -/
theorem steps_balanced {a b : Pool t} {w w' : World} (h : Steps t a w b w') (hB : Balanced t a) : Balanced t b := by
  induction h with
  | refl => exact hB
  | tail _ hs ih => exact step_balanced t hs ih
  | outside _ _ ih => exact ih

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
/-- The base case: the book `new_pool` writes (`reserved_pairs: 0`, an empty `room_reserved`). -/
theorem balanced_empty (p : Pool t) (h0 : p.reserved_pairs.val = 0) (he : p.room_reserved.dynamic_fields = []) :
    Balanced t p := by
  unfold Balanced
  rw [he, h0]
  exact ⟨trivial, rfl⟩

/-- In a balanced book one room's reservation (`pool::room_reserved`) is at most `reserved_pairs`. -/
theorem room_le_total (p : Pool t) (room : _root_.Object.ID) (hB : Balanced t p) :
    (room_reserved t p room).val ≤ p.reserved_pairs.val := by
  obtain ⟨_, hs⟩ := hB
  unfold room_reserved
  rw [contains_look]
  cases hlk : look room p.room_reserved.dynamic_fields with
  | none => exact Nat.zero_le _
  | some e =>
    have hb := borrow_look p.room_reserved room e hlk
    have := look_le_sum room _ e hlk
    simp [hb]
    omega

/-- L1.24, the capacity check: `room_for` compares natural numbers. With `reserved_after` below 2^65 and
`insert_pairs` below 2^64 (every caller passes a u64 or a sum of two), no u128 step wraps, so the check is
`next_index + 2·reserved_after + 2·insert_pairs + keep ≤ 2^20`, with `keep = 64` for new business. -/
theorem room_for_iff (p : Pool t) (ra ip : BoundedNat (2^128)) (nb : Bool) (world : World)
    (hra : ra.val < 2^65) (hip : ip.val < 2^64) :
    (room_for t p ra ip nb world).1 = true ↔
      (_root_.essey_v4_pool.Merkle_tree.next_index (active t p world).1).val + 2 * ra.val + 2 * ip.val +
        (if nb then 64 else 0) ≤ 1048576 := by
  unfold room_for
  rcases hA : active t p world with ⟨tr, w1⟩
  have hni := (_root_.essey_v4_pool.Merkle_tree.next_index tr).property
  have h2 : (2 : BoundedNat (2^128)).val = 2 := rfl
  have hc : ((BoundedNat.convert (_root_.essey_v4_pool.Merkle_tree.next_index tr)) : BoundedU128).val =
      (_root_.essey_v4_pool.Merkle_tree.next_index tr).val :=
    BoundedNat.convert_val_of_lt _ (by omega)
  have hm1 : (BoundedNat.mul (2 : BoundedNat (2^128)) ra).val = 2 * ra.val := by
    rw [bn_mul_val_of_lt _ _ (by rw [h2]; omega), h2]
  have hm2 : (BoundedNat.mul (2 : BoundedNat (2^128)) ip).val = 2 * ip.val := by
    rw [bn_mul_val_of_lt _ _ (by rw [h2]; omega), h2]
  have hk : ((BoundedNat.convert (if nb then (64 : BoundedNat (2^64)) else (0 : BoundedNat (2^64)))) :
      BoundedU128).val = if nb then 64 else 0 := by
    cases nb <;> rfl
  have hk' : (if nb then 64 else 0 : Nat) ≤ 64 := by
    cases nb <;> simp
  have hcap : ((BoundedNat.convert large_uint_u64_1048576) : BoundedU128).val = 1048576 := by
    rw [BoundedNat.convert_val_of_lt _ (by rw [large_uint_u64_1048576_val]; omega), large_uint_u64_1048576_val]
  have ha1 := bn_add_val_of_lt ((BoundedNat.convert (_root_.essey_v4_pool.Merkle_tree.next_index tr)) : BoundedU128)
    (BoundedNat.mul (2 : BoundedNat (2^128)) ra) (by rw [hc, hm1]; omega)
  have ha2 := bn_add_val_of_lt (BoundedNat.add ((BoundedNat.convert
    (_root_.essey_v4_pool.Merkle_tree.next_index tr)) : BoundedU128) (BoundedNat.mul (2 : BoundedNat (2^128)) ra))
    (BoundedNat.mul (2 : BoundedNat (2^128)) ip) (by rw [ha1, hc, hm1, hm2]; omega)
  have ha3 := bn_add_val_of_lt (BoundedNat.add (BoundedNat.add ((BoundedNat.convert
    (_root_.essey_v4_pool.Merkle_tree.next_index tr)) : BoundedU128) (BoundedNat.mul (2 : BoundedNat (2^128)) ra))
    (BoundedNat.mul (2 : BoundedNat (2^128)) ip))
    ((BoundedNat.convert (if nb then (64 : BoundedNat (2^64)) else (0 : BoundedNat (2^64)))) : BoundedU128)
    (by rw [ha2, ha1, hc, hm1, hm2, hk]; omega)
  show BoundedNat.le _ _ = true ↔ _
  rw [bn_le_iff, ha3, ha2, ha1, hc, hm1, hm2, hk, hcap]

/-- `room_for_iff` at the argument every proof-carrying entry passes: the pool's own `reserved_pairs`. -/
theorem room_for_reserved (p : Pool t) (ip : BoundedNat (2^128)) (nb : Bool) (world : World) (hip : ip.val < 2^64)
    (h : (room_for t p ((BoundedNat.convert p.reserved_pairs) : BoundedU128) ip nb world).1 = true) :
    (_root_.essey_v4_pool.Merkle_tree.next_index (active t p world).1).val + 2 * p.reserved_pairs.val +
      2 * ip.val + (if nb then 64 else 0) ≤ 1048576 := by
  have hp := p.reserved_pairs.property
  have hc : ((BoundedNat.convert p.reserved_pairs) : BoundedU128).val = p.reserved_pairs.val :=
    BoundedNat.convert_val_of_lt _ (by omega)
  have := (room_for_iff t p _ ip nb world (by rw [hc]; omega) hip).mp h
  rw [hc] at this
  exact this

/-- L1.23, admission: a `deposit` that returns found room for its pair and the 64-leaf reserve. -/
theorem deposit_admitted (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (coin : _root_.Coin.Coin t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : deposit.aborts t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world = .NoAbort) :
    (_root_.essey_v4_pool.Merkle_tree.next_index (active t p.val world).1).val + 2 * p.val.reserved_pairs.val +
      2 + 64 ≤ 1048576 := by
  obtain ⟨_, _, hroom, _, _, _⟩ := essey_v4_pool_specs.Deposit_Proofs.deposit_noabort t p cfg coin proof note
    fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx world h
  exact room_for_reserved t p.val 1 true world (by decide) hroom

/-- The same for `faucet_grant`. -/
theorem faucet_grant_admitted (p : Mutation (Pool t)) (cap : FaucetCap)
    (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : faucet_grant.aborts t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world = .NoAbort) :
    (_root_.essey_v4_pool.Merkle_tree.next_index (active t p.val world).1).val + 2 * p.val.reserved_pairs.val +
      2 + 64 ≤ 1048576 := by
  obtain ⟨_, _, hroom, _, _, _⟩ := essey_v4_pool_specs.Deposit_Proofs.faucet_grant_noabort t p cap cfg proof note
    fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock world h
  exact room_for_reserved t p.val 1 true world (by decide) hroom

/-- `joinsplit` (`transfer` is kind 1, `withdraw` kind 2) found room for its four leaves; a transfer also left the
64-leaf reserve, a withdraw may use it. -/
theorem joinsplit_admitted (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^64))
    (recipient relayer : Address) (public_amount : BoundedNat (2^256)) (encs : List (List (BoundedNat (2^8))))
    (kind : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer public_amount encs kind clock world = .NoAbort) :
    (_root_.essey_v4_pool.Merkle_tree.next_index (active t p.val world).1).val + 2 * p.val.reserved_pairs.val +
      4 + (if BoundedNat.eq kind (1 : BoundedNat (2^8)) then 64 else 0) ≤ 1048576 := by
  obtain ⟨_, _, _, _, _, hroom, _, _, _⟩ := joinsplit_noabort t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
    fee_commit relayer_fee recipient relayer public_amount encs kind clock world h
  exact room_for_reserved t p.val 2 _ world (by decide) hroom

/-- `joinsplit2` (`transfer2`) is new business: four leaves and the 64-leaf reserve. -/
theorem joinsplit2_admitted (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world = .NoAbort) :
    (_root_.essey_v4_pool.Merkle_tree.next_index (active t p.val world).1).val + 2 * p.val.reserved_pairs.val +
      4 + 64 ≤ 1048576 := by
  obtain ⟨_, _, _, _, _, _, _, _, hroom, _, _, _, _⟩ := joinsplit2_noabort t p cfg proof root n0 n1 outs eph_x
    eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock world h
  exact room_for_reserved t p.val 2 true world (by decide) hroom

end Proofs.PoolReserve
