import essey_v4.Outer
import Proofs.FaultInner

/-! Set selection and responders of `outer.move` (F3, F4), over the generated model. -/
namespace Proofs.FaultSets

open essey_v4.Outer Proofs.FaultInner

abbrev Layer := _root_.seal_.Bf_hmac_encryption.EncryptedObject

abbrev v1Servers : List Address := _root_.essey_v3_config.Seal_servers.key_servers

abbrev v2Servers : List Address := _root_.essey_v4.Seal_set_v2.key_servers

/-- The `all!` of `outer.move:118`: every pinned server from slot `i` on is among the layer's services. -/
theorem names_loop (e : Layer) (servers : List Address) (len : BoundedNat (2^64)) :
    ∀ (n : Nat) (i : BoundedNat (2^64)), len.val - i.val ≤ n →
      (names_set.labeled_0.while_0 i e len servers = true ↔
        ∀ k, i.val ≤ k → k < len.val → servers.getD k default ∈ e.services) := by
  have hl := len.property
  intro n
  induction n with
  | zero =>
    intro i hn
    rw [names_set.labeled_0.while_0.eq_1]
    have hlt : BoundedNat.lt i len = false := nat_blt_eq_false (by omega)
    simp only [hlt, Bool.false_eq_true, if_false, names_set.labeled_0.while_0.after, true_iff]
    intro k h1 h2
    omega
  | succ n ih =>
    intro i hn
    rw [names_set.labeled_0.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · have := u64_lt_false hlt
      simp only [Bool.false_eq_true, if_false, names_set.labeled_0.while_0.after, true_iff]
      intro k h1 h2
      omega
    · have hi : i.val < len.val := u64_lt_true hlt
      simp only [if_true]
      have hc : _root_.MoveVector.contains Address (_root_.seal_.Bf_hmac_encryption.services e)
          (_root_.MoveVector.borrow Address servers i) = true ↔ servers.getD i.val default ∈ e.services := by
        simp [_root_.MoveVector.contains, _root_.MoveVector.borrow, _root_.seal_.Bf_hmac_encryption.services]
      cases hx : _root_.MoveVector.contains Address (_root_.seal_.Bf_hmac_encryption.services e)
          (_root_.MoveVector.borrow Address servers i)
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, false_iff]
        intro hall
        have := hc.mpr (hall i.val (Nat.le_refl _) hi)
        rw [hx] at this
        cases this
      · simp only [Bool.not_true, Bool.false_eq_true, if_false]
        rw [ih _ (by rw [u64_add_one_val i (by omega)]; omega), u64_add_one_val i (by omega)]
        constructor
        · intro hall k h1 h2
          by_cases hk : k = i.val
          · rw [hk]; exact hc.mp hx
          · exact hall k (by omega) h2
        · intro hall k h1 h2
          exact hall k (by omega) h2

/-- `names_set` (`outer.move:115-119`): the layer's threshold is the pinned one, it names as many services as the
pinned list has servers, and every pinned server is among them. -/
theorem names_set_iff (e : Layer) (t : BoundedNat (2^8)) (servers : List Address) (hs : servers.length < 2^64) :
    names_set e t servers = true ↔
      e.threshold = t ∧ (_root_.MoveVector.length Address e.services).val = servers.length ∧
        ∀ s ∈ servers, s ∈ e.services := by
  have hlen : (_root_.MoveVector.length Address servers).val = servers.length :=
    _root_.MoveVector.length_val_of_lt _ hs
  unfold names_set names_set.labeled_0
  have hloop := names_loop e servers (_root_.MoveVector.length Address servers) _ 0 (Nat.le_refl _)
  have hmem : (∀ k, (0 : BoundedNat (2^64)).val ≤ k → k < (_root_.MoveVector.length Address servers).val →
      servers.getD k default ∈ e.services) ↔ ∀ s ∈ servers, s ∈ e.services := by
    rw [hlen]
    constructor
    · intro h s hs'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs'
      have := h k (Nat.zero_le _) hk
      simpa [List.getD_eq_getElem?_getD, hk] using this
    · intro h k _ hk
      have := h _ (List.getElem_mem hk)
      simpa [List.getD_eq_getElem?_getD, hk] using this
  cases ht : BoundedNat.eq (_root_.seal_.Bf_hmac_encryption.threshold e) t
  · simp only [Bool.false_eq_true, if_false, false_iff]
    intro ⟨h, _⟩
    have : BoundedNat.eq (_root_.seal_.Bf_hmac_encryption.threshold e) t = true := by
      show Nat.beq e.threshold.val t.val = true
      rw [h]
      exact Nat.beq_refl _
    rw [ht] at this
    cases this
  · have hte : e.threshold = t := BoundedNat.ext (Nat.eq_of_beq_eq_true ht)
    simp only [if_true]
    cases hl : BoundedNat.eq (_root_.MoveVector.length Address (_root_.seal_.Bf_hmac_encryption.services e))
        (_root_.MoveVector.length Address servers)
    · simp only [Bool.false_eq_true, if_false, false_iff]
      intro ⟨_, h, _⟩
      have : BoundedNat.eq (_root_.MoveVector.length Address (_root_.seal_.Bf_hmac_encryption.services e))
          (_root_.MoveVector.length Address servers) = true := by
        show Nat.beq (_root_.MoveVector.length Address e.services).val
          (_root_.MoveVector.length Address servers).val = true
        rw [h, hlen]
        exact Nat.beq_refl _
      rw [hl] at this
      cases this
    · have hle : (_root_.MoveVector.length Address e.services).val = servers.length := by
        rw [← hlen]
        exact Nat.eq_of_beq_eq_true hl
      simp only [if_true]
      rw [hloop, hmem]
      exact ⟨fun h => ⟨hte, hle, h⟩, fun h => h.2.2⟩

theorem v1_servers : v1Servers = [
    Address.ofNat 79639247985030029656006344098691935924814107045274642166229115571030376455832,
    Address.ofNat 38175766722949001913717611021680213288794571851795877579385798302782561914887,
    Address.ofNat 43607115349842685726877350185296883011278443625915671779163510604558205459874] := rfl

theorem v2_servers : v2Servers = [
    Address.ofNat 43607115349842685726877350185296883011278443625915671779163510604558205459874,
    Address.ofNat 38175766722949001913717611021680213288794571851795877579385798302782561914887,
    Address.ofNat 10082980872678647866936490285733366843648846334887490564170167606318056927474,
    Address.ofNat 34769463640628788130191979230981979126762970557434692393964322296161969523782,
    Address.ofNat 26147463466371774107689270677408917840456326370208421757181102244097527063970] := rfl

theorem v1_threshold : _root_.essey_v3_config.Seal_servers.threshold = (2 : BoundedNat (2^8)) := rfl

theorem v2_threshold : _root_.essey_v4.Seal_set_v2.threshold = (3 : BoundedNat (2^8)) := rfl

/-- The pinned servers of each set are pairwise distinct (`seal_servers.move:12-14`, `seal_set_v2.move:8-12`). -/
theorem v1_servers_nodup : v1Servers.Nodup := by
  rw [v1_servers]
  decide

theorem v2_servers_nodup : v2Servers.Nodup := by
  rw [v2_servers]
  decide

theorem pinned_set_eq (e : Layer) :
    pinned_set e =
      if names_set e _root_.essey_v3_config.Seal_servers.threshold v1Servers = true then (1 : BoundedNat (2^8))
      else if names_set e _root_.essey_v4.Seal_set_v2.threshold v2Servers = true then (2 : BoundedNat (2^8))
      else (0 : BoundedNat (2^8)) := rfl

theorem u8_ne : (0 : BoundedNat (2^8)) ≠ 1 ∧ (0 : BoundedNat (2^8)) ≠ 2 ∧ (1 : BoundedNat (2^8)) ≠ 2 ∧
    (2 : BoundedNat (2^8)) ≠ 1 ∧ (2 : BoundedNat (2^8)) ≠ 3 := by
  decide

theorem names_v1 (e : Layer) :
    names_set e _root_.essey_v3_config.Seal_servers.threshold v1Servers = true ↔
      e.threshold = (2 : BoundedNat (2^8)) ∧ (_root_.MoveVector.length Address e.services).val = 3 ∧
        ∀ s ∈ v1Servers, s ∈ e.services :=
  names_set_iff e _root_.essey_v3_config.Seal_servers.threshold v1Servers (by rw [v1_servers]; decide)

theorem names_v2 (e : Layer) :
    names_set e _root_.essey_v4.Seal_set_v2.threshold v2Servers = true ↔
      e.threshold = (3 : BoundedNat (2^8)) ∧ (_root_.MoveVector.length Address e.services).val = 5 ∧
        ∀ s ∈ v2Servers, s ∈ e.services :=
  names_set_iff e _root_.essey_v4.Seal_set_v2.threshold v2Servers (by rw [v2_servers]; decide)

/-- F3. The two set tests exclude each other: the pinned thresholds differ (`seal_servers.move:6`,
`seal_set_v2.move:6`). -/
theorem names_exclusive (e : Layer)
    (h1 : names_set e _root_.essey_v3_config.Seal_servers.threshold v1Servers = true)
    (h2 : names_set e _root_.essey_v4.Seal_set_v2.threshold v2Servers = true) : False := by
  have a := ((names_v1 e).mp h1).1
  have b := ((names_v2 e).mp h2).1
  rw [a] at b
  exact u8_ne.2.2.2.2 b

/-- F3. `pinned_set` (`outer.move:109-113`) answers 1 exactly for a layer that names threshold 2 and three services
containing the three V1 servers. -/
theorem pinned_set_one (e : Layer) :
    pinned_set e = (1 : BoundedNat (2^8)) ↔
      e.threshold = (2 : BoundedNat (2^8)) ∧ (_root_.MoveVector.length Address e.services).val = 3 ∧
        ∀ s ∈ v1Servers, s ∈ e.services := by
  rw [pinned_set_eq, ← names_v1]
  cases h1 : names_set e _root_.essey_v3_config.Seal_servers.threshold v1Servers
  · cases h2 : names_set e _root_.essey_v4.Seal_set_v2.threshold v2Servers
    · simp [u8_ne.1]
    · simp [u8_ne.2.2.2.1]
  · simp

/-- F3. `pinned_set` answers 2 exactly for a layer that names threshold 3 and five services containing the five V2
servers. The V1 test runs first (`outer.move:110`) and cannot also hold. -/
theorem pinned_set_two (e : Layer) :
    pinned_set e = (2 : BoundedNat (2^8)) ↔
      e.threshold = (3 : BoundedNat (2^8)) ∧ (_root_.MoveVector.length Address e.services).val = 5 ∧
        ∀ s ∈ v2Servers, s ∈ e.services := by
  rw [pinned_set_eq, ← names_v2]
  cases h1 : names_set e _root_.essey_v3_config.Seal_servers.threshold v1Servers
  · cases h2 : names_set e _root_.essey_v4.Seal_set_v2.threshold v2Servers
    · simp [u8_ne.2.1]
    · simp
  · cases h2 : names_set e _root_.essey_v4.Seal_set_v2.threshold v2Servers
    · simp [u8_ne.2.2.1]
    · exact absurd (names_exclusive e h1 h2) id

/-- F3. Any other layer gets 0. -/
theorem pinned_set_zero (e : Layer) :
    pinned_set e = (0 : BoundedNat (2^8)) ↔
      names_set e _root_.essey_v3_config.Seal_servers.threshold v1Servers = false ∧
        names_set e _root_.essey_v4.Seal_set_v2.threshold v2Servers = false := by
  rw [pinned_set_eq]
  cases h1 : names_set e _root_.essey_v3_config.Seal_servers.threshold v1Servers
  · cases h2 : names_set e _root_.essey_v4.Seal_set_v2.threshold v2Servers
    · simp
    · simp [Ne.symm u8_ne.2.1]
  · simp [Ne.symm u8_ne.1]

theorem pinned_set_cases (e : Layer) :
    pinned_set e = (0 : BoundedNat (2^8)) ∨ pinned_set e = (1 : BoundedNat (2^8)) ∨
      pinned_set e = (2 : BoundedNat (2^8)) := by
  rw [pinned_set_eq]
  cases names_set e _root_.essey_v3_config.Seal_servers.threshold v1Servers <;>
    cases names_set e _root_.essey_v4.Seal_set_v2.threshold v2Servers <;> simp

theorem names_aborts_loop (e : Layer) (servers : List Address) (len : BoundedNat (2^64))
    (hlen : len.val ≤ servers.length) :
    ∀ (n : Nat) (i : BoundedNat (2^64)), len.val - i.val ≤ n →
      names_set.aborts.labeled_0.verdict.while_0 i e len servers = .NoAbort := by
  have hl := len.property
  intro n
  induction n with
  | zero =>
    intro i hn
    rw [names_set.aborts.labeled_0.verdict.while_0.eq_1]
    have hlt : BoundedNat.lt i len = false := nat_blt_eq_false (by omega)
    simp [names_set.aborts.labeled_0.verdict.while_0_step, hlt, names_set.aborts.labeled_0.verdict.while_0.after]
  | succ n ih =>
    intro i hn
    rw [names_set.aborts.labeled_0.verdict.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp [names_set.aborts.labeled_0.verdict.while_0_step, hlt, names_set.aborts.labeled_0.verdict.while_0.after]
    · have hi : i.val < len.val := u64_lt_true hlt
      have h3 : _root_.MoveVector.borrow.aborts Address servers i = false := by
        simp [_root_.MoveVector.borrow.aborts]
        omega
      have h4 := u64_add_aborts i 1 (by show i.val + 1 < 2^64; omega)
      have h5 : ∀ (v : List Address) (x : Address), _root_.MoveVector.contains.aborts Address v x = false := by
        intro v x
        simp [_root_.MoveVector.contains.aborts]
      cases hx : _root_.MoveVector.contains Address (_root_.seal_.Bf_hmac_encryption.services e)
          (_root_.MoveVector.borrow Address servers i)
      · simp only [names_set.aborts.labeled_0.verdict.while_0_step, hlt, h3, h5, hx, if_true, Bool.false_eq_true,
          if_false, _root_.seal_.Bf_hmac_encryption.services.aborts, Bool.not_false]
      · simp only [names_set.aborts.labeled_0.verdict.while_0_step, hlt, h3, h4, h5, hx, if_true,
          Bool.false_eq_true, if_false, _root_.seal_.Bf_hmac_encryption.services.aborts, Bool.not_true]
        exact ih _ (by rw [u64_add_one_val i (by omega)]; omega)

theorem names_set_aborts (e : Layer) (t : BoundedNat (2^8)) (servers : List Address) (hs : servers.length < 2^64) :
    names_set.aborts e t servers = .NoAbort := by
  have hlen : (_root_.MoveVector.length Address servers).val = servers.length :=
    _root_.MoveVector.length_val_of_lt _ hs
  have hv := names_aborts_loop e servers (_root_.MoveVector.length Address servers) (by omega) _ 0 (Nat.le_refl _)
  unfold names_set.aborts names_set.aborts.labeled_0.verdict
  simp only [_root_.seal_.Bf_hmac_encryption.threshold.aborts, _root_.seal_.Bf_hmac_encryption.services.aborts, hv,
    names_set.aborts.cont_0]
  split <;> (try split) <;> rfl

/-- F3, abort half. `pinned_set` aborts for no layer. -/
theorem pinned_set_aborts (e : Layer) : pinned_set.aborts e = .NoAbort := by
  have h1 := names_set_aborts e _root_.essey_v3_config.Seal_servers.threshold v1Servers (by rw [v1_servers]; decide)
  have h2 := names_set_aborts e _root_.essey_v4.Seal_set_v2.threshold v2Servers (by rw [v2_servers]; decide)
  have k1 : _root_.essey_v3_config.Seal_servers.key_servers.aborts = .NoAbort := rfl
  have k2 : _root_.essey_v4.Seal_set_v2.key_servers.aborts = .NoAbort := rfl
  unfold pinned_set.aborts
  simp only [_root_.essey_v3_config.Seal_servers.threshold.aborts, _root_.essey_v4.Seal_set_v2.threshold.aborts, k1,
    k2, h1, h2]
  split <;> (try split) <;> rfl

abbrev Key := _root_.seal_.Bf_hmac_encryption.PublicKey

/-- The public key `outer.move:136` builds for slot `x` of a server list. -/
noncomputable def slotKey (servers : List Address) (pks : List (List (BoundedNat (2^8)))) (x : BoundedNat (2^64)) : Key :=
  _root_.seal_.Bf_hmac_encryption.new_public_key (_root_.Object.id_from_address (servers.getD x.val default))
    (pks.getD x.val default)

/-- The test of `outer.move:134` along the answer order: each index is a slot of the list and was not seen. -/
def slotsOk (slots : Nat) : List (BoundedNat (2^64)) → List (BoundedNat (2^64)) → Bool
  | _, [] => true
  | seen, x :: rest => decide (x.val < slots) && !seen.contains x && slotsOk slots (seen ++ [x]) rest

theorem slotsOk_iff (slots : Nat) : ∀ (rest seen : List (BoundedNat (2^64))),
    slotsOk slots seen rest = true ↔
      (∀ x ∈ rest, x.val < slots) ∧ rest.Nodup ∧ ∀ x ∈ rest, x ∉ seen
  | [], seen => by simp [slotsOk]
  | x :: rest, seen => by
    simp only [slotsOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', slotsOk_iff slots rest (seen ++ [x]),
      List.mem_cons, List.nodup_cons, List.mem_append, List.not_mem_nil, or_false]
    constructor
    · intro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      have hns : x ∉ seen := by
        intro hm
        rw [List.contains_iff_mem.mpr hm] at h2
        cases h2
      refine ⟨?_, ⟨?_, h4⟩, ?_⟩
      · intro y hy
        rcases hy with rfl | hy
        · exact h1
        · exact h3 y hy
      · intro hm
        exact h5 x hm (Or.inr rfl)
      · intro y hy
        rcases hy with rfl | hy
        · exact hns
        · exact fun hm => h5 y hy (Or.inl hm)
    · intro ⟨h1, ⟨h2, h3⟩, h4⟩
      refine ⟨⟨h1 x (Or.inl rfl), ?_⟩, fun y hy => h1 y (Or.inr hy), h3, ?_⟩
      · cases hc : seen.contains x
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) (h4 x (Or.inl rfl))
      · intro y hy hm
        rcases hm with hm | rfl
        · exact h4 y (Or.inr hy) hm
        · exact h2 hy

theorem drop_cons_getD {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l.drop i = l.getD i default :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]
  simp [List.getD_eq_getElem?_getD, h]

/-- The loop of `outer.move:133-137`, abort side: it returns exactly when every remaining index passes the slot test,
and otherwise aborts with `E_FAULT_KEYS`. -/
theorem responder_aborts_loop (idx : List (BoundedNat (2^64))) (servers : List Address)
    (pks : List (List (BoundedNat (2^8)))) (len : BoundedNat (2^64)) (hlen : len.val = idx.length)
    (hs : servers.length < 2^64) (hp : pks.length = servers.length) :
    ∀ (n : Nat) (i : BoundedNat (2^64)) (out : List Key) (seen : List (BoundedNat (2^64))), len.val - i.val ≤ n →
      i.val ≤ len.val →
      responder_keys.aborts.while_0 i out seen idx servers pks len =
        if slotsOk servers.length seen (idx.drop i.val) then .NoAbort
        else .Aborted { code := large_uint_u64_47061 } := by
  have hl := len.property
  have hsl : (_root_.MoveVector.length Address servers).val = servers.length :=
    _root_.MoveVector.length_val_of_lt _ hs
  intro n
  induction n with
  | zero =>
    intro i out seen hn hi
    rw [responder_keys.aborts.while_0.eq_1]
    have hlt : BoundedNat.lt i len = false := nat_blt_eq_false (by omega)
    have hd : idx.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [responder_keys.aborts.while_0_step, hlt, responder_keys.aborts.while_0.after, hd, slotsOk]
  | succ n ih =>
    intro i out seen hn hi
    rw [responder_keys.aborts.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · have := u64_lt_false hlt
      have hd : idx.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [responder_keys.aborts.while_0_step, hlt, responder_keys.aborts.while_0.after, hd, slotsOk]
    · have hi' : i.val < len.val := u64_lt_true hlt
      have h3 : _root_.MoveVector.borrow.aborts (BoundedNat (2^64)) idx i = false := by
        simp [_root_.MoveVector.borrow.aborts]
        omega
      have h4 := u64_add_aborts i 1 (by show i.val + 1 < 2^64; omega)
      have h5 : ∀ (v : List (BoundedNat (2^64))) (x : BoundedNat (2^64)),
          _root_.MoveVector.contains.aborts (BoundedNat (2^64)) v x = false := by
        intro v x
        simp [_root_.MoveVector.contains.aborts]
      have hb : _root_.MoveVector.borrow (BoundedNat (2^64)) idx i = idx.getD i.val default := rfl
      rw [drop_cons_getD idx i.val (by omega)]
      generalize idx.getD i.val default = x at *
      cases hx : BoundedNat.lt x (_root_.MoveVector.length Address servers)
      · have hnx : ¬ x.val < servers.length := by
          have := u64_lt_false hx
          omega
        simp only [responder_keys.aborts.while_0_step, hlt, h3, hb, hx, if_true, Bool.false_eq_true, if_false,
          responder_keys.aborts.while_0.cont_0, slotsOk, hnx, decide_false, Bool.false_and]
      · have hxs : x.val < servers.length := by
          have := u64_lt_true hx
          omega
        cases hc : _root_.MoveVector.contains (BoundedNat (2^64)) seen x
        · have h6 : _root_.MoveVector.borrow.aborts Address servers x = false := by
            simp [_root_.MoveVector.borrow.aborts]
            omega
          have h7 : _root_.MoveVector.borrow.aborts (List (BoundedNat (2^8))) pks x = false := by
            simp [_root_.MoveVector.borrow.aborts]
            omega
          simp only [responder_keys.aborts.while_0_step, hlt, h3, h4, h5, h6, h7, hb, hx, hc, if_true,
            Bool.false_eq_true, if_false, responder_keys.aborts.while_0.cont_0,
            responder_keys.aborts.while_0.cont_0.cont_0, Bool.not_false,
            _root_.seal_.Bf_hmac_encryption.new_public_key.aborts, slotsOk, hxs, decide_true, Bool.true_and,
            Prover.Mutation.Mutation.val_ofLocal]
          rw [ih _ _ _ (by rw [u64_add_one_val i (by omega)]; omega) (by rw [u64_add_one_val i (by omega)]; omega),
            u64_add_one_val i (by omega)]
          rfl
        · simp only [responder_keys.aborts.while_0_step, hlt, h3, h5, hb, hx, hc, if_true, Bool.false_eq_true,
            if_false, responder_keys.aborts.while_0.cont_0, Bool.not_true, slotsOk, Bool.and_false,
            Bool.false_and]

/-- The loop of `outer.move:133-137`, value side: one key per index, in answer order. -/
theorem responder_loop (idx : List (BoundedNat (2^64))) (servers : List Address)
    (pks : List (List (BoundedNat (2^8)))) (len : BoundedNat (2^64)) (hlen : len.val = idx.length)
    (hs : servers.length < 2^64) :
    ∀ (n : Nat) (i : BoundedNat (2^64)) (out : List Key) (seen : List (BoundedNat (2^64))), len.val - i.val ≤ n →
      i.val ≤ len.val → slotsOk servers.length seen (idx.drop i.val) = true →
      responder_keys.while_0 i out seen idx servers pks len = out ++ (idx.drop i.val).map (slotKey servers pks) := by
  have hl := len.property
  have hsl : (_root_.MoveVector.length Address servers).val = servers.length :=
    _root_.MoveVector.length_val_of_lt _ hs
  intro n
  induction n with
  | zero =>
    intro i out seen hn hi hok
    rw [responder_keys.while_0.eq_1]
    have hlt : BoundedNat.lt i len = false := nat_blt_eq_false (by omega)
    have hd : idx.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [hlt, responder_keys.while_0.after, hd]
  | succ n ih =>
    intro i out seen hn hi hok
    rw [responder_keys.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · have := u64_lt_false hlt
      have hd : idx.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [responder_keys.while_0.after, hd]
    · have hi' : i.val < len.val := u64_lt_true hlt
      have hb : _root_.MoveVector.borrow (BoundedNat (2^64)) idx i = idx.getD i.val default := rfl
      rw [drop_cons_getD idx i.val (by omega)] at hok ⊢
      generalize idx.getD i.val default = x at *
      simp only [slotsOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨hxs, hc⟩, hrest⟩ := hok
      have hx : BoundedNat.lt x (_root_.MoveVector.length Address servers) = true :=
        nat_blt_eq_true (by rw [hsl]; exact hxs)
      have hc' : _root_.MoveVector.contains (BoundedNat (2^64)) seen x = false := hc
      simp only [if_true, hb, hx, hc', Bool.not_false, Prover.Mutation.Mutation.val_ofLocal]
      rw [ih _ _ _ (by rw [u64_add_one_val i (by omega)]; omega) (by rw [u64_add_one_val i (by omega)]; omega)
        (by rw [u64_add_one_val i (by omega)]; exact hrest), u64_add_one_val i (by omega)]
      simp [_root_.MoveVector.push_back, slotKey, _root_.MoveVector.borrow]

theorem set_keys_eq (set : BoundedNat (2^8)) :
    set_keys set =
      if BoundedNat.eq set (1 : BoundedNat (2^8)) = true then
        (_root_.essey_v3_config.Seal_servers.threshold, v1Servers, _root_.essey_v3_config.Seal_servers.public_keys)
      else (_root_.essey_v4.Seal_set_v2.threshold, v2Servers, _root_.essey_v4.Seal_set_v2.public_keys) := rfl

theorem set_keys_aborts (set : BoundedNat (2^8)) : set_keys.aborts set = .NoAbort := by
  cases h : BoundedNat.eq set (1 : BoundedNat (2^8)) <;> simp only [set_keys.aborts, h] <;> rfl

/-- `set_keys` (`outer.move:121-124`): set 1 is the V1 list, every other id the V2 list; each has one key per server. -/
theorem set_keys_shape (set : BoundedNat (2^8)) :
    (set_keys set).2.1.length < 2^64 ∧ (set_keys set).2.2.length = (set_keys set).2.1.length := by
  rw [set_keys_eq]
  cases BoundedNat.eq set (1 : BoundedNat (2^8))
  · simp only [Bool.false_eq_true, if_false]
    exact ⟨by decide, by decide⟩
  · simp only [if_true]
    exact ⟨by decide, by decide⟩

/-- The abort code of `outer.move:27` as a number. -/
theorem code_fault_keys : large_uint_u64_47061.val = 47061 := large_uint_u64_47061_val

/-- The whole test of `responder_keys` (`outer.move:130-134`) for a set's threshold and server count. -/
def respondersOk (threshold : BoundedNat (2^8)) (slots : Nat) (idx : List (BoundedNat (2^64)))
    (count : BoundedNat (2^64)) : Bool :=
  decide (idx.length = count.val) && decide (threshold.val ≤ count.val) && slotsOk slots [] idx

theorem respondersOk_iff (threshold : BoundedNat (2^8)) (slots : Nat) (idx : List (BoundedNat (2^64)))
    (count : BoundedNat (2^64)) :
    respondersOk threshold slots idx count = true ↔
      idx.length = count.val ∧ threshold.val ≤ count.val ∧ (∀ x ∈ idx, x.val < slots) ∧ idx.Nodup := by
  simp [respondersOk, slotsOk_iff, and_assoc]

/-- F4, abort side. `responder_keys` (`outer.move:128-138`) returns only if the index count is the key count, the
count reaches the set's threshold, every index is a slot of the set's server list and no index repeats. When the count
or threshold test of `outer.move:131` fails it aborts with `E_FAULT_KEYS` (47061), before any key is decoded. The
converse is not stated: each answer decodes a pinned key as a G2 point (`outer.move:135`), which the VM aborts on for
an invalid encoding and the model never does (`TRUST-LEDGER.md`, pinned Seal keys). -/
theorem responder_keys_aborts (set : BoundedNat (2^8)) (idx : List (BoundedNat (2^64))) (count : BoundedNat (2^64))
    (hidx : idx.length < 2^64) :
    (responder_keys.aborts set idx count = .NoAbort →
        respondersOk (set_keys set).1 (set_keys set).2.1.length idx count = true) ∧
      (¬ (idx.length = count.val ∧ (set_keys set).1.val ≤ count.val) →
        responder_keys.aborts set idx count = .Aborted { code := large_uint_u64_47061 }) := by
  have hmodel : responder_keys.aborts set idx count =
      if respondersOk (set_keys set).1 (set_keys set).2.1.length idx count then .NoAbort
      else .Aborted { code := large_uint_u64_47061 } := by
    have hshape := set_keys_shape set
    unfold responder_keys.aborts
    rw [set_keys_aborts]
    rcases hsk : set_keys set with ⟨t, servers, pks⟩
    rw [hsk] at hshape
    have hil : (_root_.MoveVector.length (BoundedNat (2^64)) idx).val = idx.length :=
      _root_.MoveVector.length_val_of_lt _ hidx
    have hcv : ((BoundedNat.convert t : BoundedU64)).val = t.val :=
      BoundedNat.convert_val_of_lt t (Nat.lt_trans t.property (by decide))
    simp only [respondersOk]
    cases he : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^64)) idx) count
    · have hne : ¬ idx.length = count.val := by
        intro h
        have : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^64)) idx) count = true := by
          show Nat.beq (_root_.MoveVector.length (BoundedNat (2^64)) idx).val count.val = true
          rw [hil, h]
          exact Nat.beq_refl _
        rw [he] at this
        cases this
      simp [hne]
    · have heq : idx.length = count.val := by
        rw [← hil]
        exact Nat.eq_of_beq_eq_true he
      cases hg : BoundedNat.ge count (BoundedNat.convert t : BoundedU64)
      · have hlt : ¬ t.val ≤ count.val := by
          intro h
          have : BoundedNat.ge count (BoundedNat.convert t : BoundedU64) = true := by
            show (!Nat.blt count.val ((BoundedNat.convert t : BoundedU64)).val) = true
            rw [hcv, nat_blt_eq_false (by omega)]
            rfl
          rw [hg] at this
          cases this
        simp [hlt]
      · have hle : t.val ≤ count.val := by
          have h : (!Nat.blt count.val ((BoundedNat.convert t : BoundedU64)).val) = true := hg
          rw [hcv] at h
          cases hb : Nat.blt count.val t.val
          · exact Nat.le_of_not_lt (fun hlt => by rw [nat_blt_eq_true hlt] at hb; cases hb)
          · rw [hb] at h
            cases h
        have hloop := responder_aborts_loop idx servers pks (_root_.MoveVector.length (BoundedNat (2^64)) idx) hil
          hshape.1 hshape.2 _ 0 [] [] (Nat.le_refl _) (Nat.zero_le _)
        simp only [if_true, heq, hle, decide_true, Bool.true_and]
        exact hloop
  rw [hmodel]
  refine ⟨fun h => ?_, fun hn => ?_⟩
  · cases hok : respondersOk (set_keys set).1 (set_keys set).2.1.length idx count
    · simp [hok] at h
    · rfl
  · have hok : respondersOk (set_keys set).1 (set_keys set).2.1.length idx count = false := by
      cases hb : respondersOk (set_keys set).1 (set_keys set).2.1.length idx count
      · rfl
      · obtain ⟨h1, h2, _⟩ := (respondersOk_iff _ _ _ _).1 hb
        exact absurd ⟨h1, h2⟩ hn
    simp [hok]

/-- F4, result. A returning `responder_keys` gives, for answer `j`, the pinned server and key of slot
`key_indices[j]` of the same set. -/
theorem responder_keys_eq (set : BoundedNat (2^8)) (idx : List (BoundedNat (2^64))) (count : BoundedNat (2^64))
    (hidx : idx.length < 2^64)
    (hok : respondersOk (set_keys set).1 (set_keys set).2.1.length idx count = true) :
    responder_keys set idx count = idx.map (slotKey (set_keys set).2.1 (set_keys set).2.2) := by
  have hshape := set_keys_shape set
  unfold responder_keys
  rcases hsk : set_keys set with ⟨t, servers, pks⟩
  rw [hsk] at hshape hok
  have hil : (_root_.MoveVector.length (BoundedNat (2^64)) idx).val = idx.length :=
    _root_.MoveVector.length_val_of_lt _ hidx
  have hcv : ((BoundedNat.convert t : BoundedU64)).val = t.val :=
    BoundedNat.convert_val_of_lt t (Nat.lt_trans t.property (by decide))
  obtain ⟨h1, h2, h3⟩ : idx.length = count.val ∧ t.val ≤ count.val ∧ slotsOk servers.length [] idx = true := by
    simpa [respondersOk, and_assoc] using hok
  have he : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^64)) idx) count = true := by
    show Nat.beq (_root_.MoveVector.length (BoundedNat (2^64)) idx).val count.val = true
    rw [hil, h1]
    exact Nat.beq_refl _
  have hg : BoundedNat.ge count (BoundedNat.convert t : BoundedU64) = true := by
    show (!Nat.blt count.val ((BoundedNat.convert t : BoundedU64)).val) = true
    rw [hcv, nat_blt_eq_false (by omega)]
    rfl
  have hloop := responder_loop idx servers pks (_root_.MoveVector.length (BoundedNat (2^64)) idx) hil hshape.1 _ 0
    [] [] (Nat.le_refl _) (Nat.zero_le _) h3
  simp only [he, hg, if_true]
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  simpa [_root_.MoveVector.empty, h0] using hloop

/-- The `zip_map!` of `outer.move:142`, value side: the loop pops both reversed lists from the back, so it pairs the
lists front to front. -/
theorem pinned_loop (len : BoundedNat (2^64)) :
    ∀ (a : List Address) (b : List (List (BoundedNat (2^8)))) (out : List Key) (i : BoundedNat (2^64)),
      a.length = b.length → i.val + a.length = len.val →
      pinned_public_keys.while_0 out a.reverse b.reverse i len =
        out ++ (List.zip a b).map (fun sp => _root_.seal_.Bf_hmac_encryption.new_public_key
          (_root_.Object.id_from_address sp.1) sp.2) := by
  have hl := len.property
  intro a
  induction a with
  | nil =>
    intro b out i hab hi
    rw [pinned_public_keys.while_0.eq_1]
    have hlt : BoundedNat.lt i len = false := nat_blt_eq_false (by simp at hi; omega)
    simp [hlt, pinned_public_keys.while_0.after]
  | cons x a ih =>
    intro b out i hab hi
    cases b with
    | nil => simp at hab
    | cons y b =>
      rw [pinned_public_keys.while_0.eq_1]
      have hi' : i.val + (a.length + 1) = len.val := by simpa using hi
      have hlt : BoundedNat.lt i len = true := nat_blt_eq_true (by omega)
      have hpa : _root_.MoveVector.pop_back Address (x :: a).reverse = (x, a.reverse) := by
        simp [_root_.MoveVector.pop_back, List.getD_eq_getElem?_getD]
      have hpb : _root_.MoveVector.pop_back (List (BoundedNat (2^8))) (y :: b).reverse = (y, b.reverse) := by
        simp [_root_.MoveVector.pop_back, List.getD_eq_getElem?_getD]
      simp only [hlt, if_true, Prover.Mutation.Mutation.val_ofLocal, hpa, hpb]
      rw [ih b _ _ (by simpa using hab) (by rw [u64_add_one_val i (by omega)]; omega)]
      simp [_root_.MoveVector.push_back]

/-- F4. `pinned_public_keys(set)` (`outer.move:140-143`) is the whole set in slot order: server `j` with key `j`. -/
theorem pinned_public_keys_eq (set : BoundedNat (2^8)) :
    pinned_public_keys set =
      (List.zip (set_keys set).2.1 (set_keys set).2.2).map (fun sp =>
        _root_.seal_.Bf_hmac_encryption.new_public_key (_root_.Object.id_from_address sp.1) sp.2) := by
  have hshape := set_keys_shape set
  unfold pinned_public_keys
  rcases hsk : set_keys set with ⟨t, servers, pks⟩
  rw [hsk] at hshape
  have hs1 : servers.length < 2^64 := hshape.1
  have hs2 : pks.length = servers.length := hshape.2
  have hsl : (_root_.MoveVector.length Address servers).val = servers.length :=
    _root_.MoveVector.length_val_of_lt _ hs1
  have hrl : (_root_.MoveVector.length (List (BoundedNat (2^8)))
      (_root_.MoveVector.reverse (List (BoundedNat (2^8))) pks)).val = servers.length := by
    rw [_root_.MoveVector.length_val_of_lt _ (by simp [_root_.MoveVector.reverse]; omega)]
    simp [_root_.MoveVector.reverse, hs2]
  have he : BoundedNat.eq (_root_.MoveVector.length Address servers)
      (_root_.MoveVector.length (List (BoundedNat (2^8)))
        (_root_.MoveVector.reverse (List (BoundedNat (2^8))) pks)) = true := by
    show Nat.beq (_root_.MoveVector.length Address servers).val _ = true
    rw [hsl, hrl]
    exact Nat.beq_refl _
  have hlen : (_root_.MoveVector.length Address (_root_.MoveVector.reverse Address servers)).val =
      servers.length := by
    rw [_root_.MoveVector.length_val_of_lt _ (by simp [_root_.MoveVector.reverse]; omega)]
    simp [_root_.MoveVector.reverse]
  have hloop := pinned_loop (_root_.MoveVector.length Address (_root_.MoveVector.reverse Address servers)) servers
    pks [] 0 hs2.symm (by rw [hlen]; show 0 + servers.length = servers.length; omega)
  simp only [Prover.Mutation.Mutation.val_ofLocal, he, if_true]
  simpa [_root_.MoveVector.empty, _root_.MoveVector.reverse] using hloop

theorem pinned_aborts_loop (len : BoundedNat (2^64)) :
    ∀ (a : List Address) (b : List (List (BoundedNat (2^8)))) (out : List Key) (i : BoundedNat (2^64)),
      a.length = b.length → i.val + a.length = len.val →
      pinned_public_keys.aborts.while_0 out a.reverse b.reverse i len = .NoAbort := by
  have hl := len.property
  intro a
  induction a with
  | nil =>
    intro b out i hab hi
    cases b with
    | cons y b => simp at hab
    | nil =>
      rw [pinned_public_keys.aborts.while_0.eq_1]
      have hlt : BoundedNat.lt i len = false := nat_blt_eq_false (by simp at hi; omega)
      simp [pinned_public_keys.aborts.while_0_step, hlt, pinned_public_keys.aborts.while_0.after,
        _root_.MoveVector.destroy_empty.aborts]
  | cons x a ih =>
    intro b out i hab hi
    cases b with
    | nil => simp at hab
    | cons y b =>
      rw [pinned_public_keys.aborts.while_0.eq_1]
      have hi' : i.val + (a.length + 1) = len.val := by simpa using hi
      have hlt : BoundedNat.lt i len = true := nat_blt_eq_true (by omega)
      have hpa : _root_.MoveVector.pop_back Address (x :: a).reverse = (x, a.reverse) := by
        simp [_root_.MoveVector.pop_back, List.getD_eq_getElem?_getD]
      have hpb : _root_.MoveVector.pop_back (List (BoundedNat (2^8))) (y :: b).reverse = (y, b.reverse) := by
        simp [_root_.MoveVector.pop_back, List.getD_eq_getElem?_getD]
      have hea : _root_.MoveVector.pop_back.aborts Address (x :: a).reverse = false := by
        simp [_root_.MoveVector.pop_back.aborts]
      have heb : _root_.MoveVector.pop_back.aborts (List (BoundedNat (2^8))) (y :: b).reverse = false := by
        simp [_root_.MoveVector.pop_back.aborts]
      have h4 := u64_add_aborts i 1 (by show i.val + 1 < 2^64; omega)
      simp only [pinned_public_keys.aborts.while_0_step, hlt, if_true, Prover.Mutation.Mutation.val_ofLocal, hpa, hpb,
        hea, heb, h4, Bool.false_eq_true, if_false, _root_.seal_.Bf_hmac_encryption.new_public_key.aborts]
      exact ih b _ _ (by simpa using hab) (by rw [u64_add_one_val i (by omega)]; omega)

/-- The model's `pinned_public_keys` aborts for no set id: both pinned lists have one key per server. A model fact
only: the VM also decodes each key as a G2 point and aborts on an invalid encoding, which the model never does
(`TRUST-LEDGER.md`, pinned Seal keys), so no spec of `sets.move` states it. -/
theorem pinned_public_keys_aborts (set : BoundedNat (2^8)) : pinned_public_keys.aborts set = .NoAbort := by
  have hshape := set_keys_shape set
  unfold pinned_public_keys.aborts
  rw [set_keys_aborts]
  rcases hsk : set_keys set with ⟨t, servers, pks⟩
  rw [hsk] at hshape
  have hs1 : servers.length < 2^64 := hshape.1
  have hs2 : pks.length = servers.length := hshape.2
  have hsl : (_root_.MoveVector.length Address servers).val = servers.length :=
    _root_.MoveVector.length_val_of_lt _ hs1
  have hrl : (_root_.MoveVector.length (List (BoundedNat (2^8)))
      (_root_.MoveVector.reverse (List (BoundedNat (2^8))) pks)).val = servers.length := by
    rw [_root_.MoveVector.length_val_of_lt _ (by simp [_root_.MoveVector.reverse]; omega)]
    simp [_root_.MoveVector.reverse, hs2]
  have he : BoundedNat.eq (_root_.MoveVector.length Address servers)
      (_root_.MoveVector.length (List (BoundedNat (2^8)))
        (_root_.MoveVector.reverse (List (BoundedNat (2^8))) pks)) = true := by
    show Nat.beq (_root_.MoveVector.length Address servers).val _ = true
    rw [hsl, hrl]
    exact Nat.beq_refl _
  have hlen : (_root_.MoveVector.length Address (_root_.MoveVector.reverse Address servers)).val =
      servers.length := by
    rw [_root_.MoveVector.length_val_of_lt _ (by simp [_root_.MoveVector.reverse]; omega)]
    simp [_root_.MoveVector.reverse]
  have hloop := pinned_aborts_loop (_root_.MoveVector.length Address (_root_.MoveVector.reverse Address servers))
    servers pks [] 0 hs2.symm (by rw [hlen]; show 0 + servers.length = servers.length; omega)
  simp only [Prover.Mutation.Mutation.val_ofLocal, he, if_true]
  simpa [_root_.MoveVector.empty, _root_.MoveVector.reverse] using hloop

/-- F4, without a length bound: a returning `responder_keys` had as many indices as keys and at least the set's
threshold of them (`outer.move:130-131`). -/
theorem responder_keys_returns (set : BoundedNat (2^8)) (idx : List (BoundedNat (2^64))) (count : BoundedNat (2^64))
    (h : responder_keys.aborts set idx count = .NoAbort) :
    BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^64)) idx) count = true ∧
      (set_keys set).1.val ≤ count.val := by
  unfold responder_keys.aborts at h
  rw [set_keys_aborts] at h
  rcases hsk : set_keys set with ⟨t, servers, pks⟩
  rw [hsk] at h
  have hcv : ((BoundedNat.convert t : BoundedU64)).val = t.val :=
    BoundedNat.convert_val_of_lt t (Nat.lt_trans t.property (by decide))
  cases he : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^64)) idx) count
  · simp [he] at h
  · cases hg : BoundedNat.ge count (BoundedNat.convert t : BoundedU64)
    · simp [he, hg] at h
    · refine ⟨rfl, ?_⟩
      have hb : (!Nat.blt count.val ((BoundedNat.convert t : BoundedU64)).val) = true := hg
      rw [hcv] at hb
      cases hlt : Nat.blt count.val t.val
      · exact Nat.le_of_not_lt (fun hl => by rw [nat_blt_eq_true hl] at hlt; cases hlt)
      · rw [hlt] at hb
        cases hb

end Proofs.FaultSets
