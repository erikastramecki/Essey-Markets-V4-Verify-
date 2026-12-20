-- sui-lean:proof-source v1
import essey_v4_digest_specs.Inner

-- sui-lean:obligation-fingerprint v1 name=inner_digest_correct sha256=649959badc9a34a5b9c966d42420bb83b56dadc30c6a41a8b41430bbb1a5b4e1
namespace essey_v4_digest_specs.Inner_Proofs

open essey_v4_digest_specs.Inner

theorem inner_tag : essey_v4.Domains.dom_v4k = large_uint_u256_7310313288124216427 := by
  apply BoundedNat.ext
  rw [essey_v4.Domains.dom_v4k, essey_v4.Domains.large_uint_u256_7310313288124216427_val, large_uint_u256_7310313288124216427_val]

/-- The loop of `slice` copies `k` more elements of `d`, from place `from + i` on. -/
theorem slice_loop (d : List (BoundedNat (2^256))) (n from_ : BoundedNat (2^64)) (hfit : from_.val + n.val < 2^64) :
    ∀ (k : Nat) (out : List (BoundedNat (2^256))) (i : BoundedNat (2^64)), i.val + k = n.val →
      essey_v4.Outer.slice.while_0 out i d n from_ =
        out ++ (List.range' i.val k).map (fun j => d.getD (from_.val + j) default) := by
  intro k
  induction k with
  | zero =>
    intro out i h
    have hlt : BoundedNat.lt i n = false := by
      apply (bn_lt_eq_false_iff _ _).mpr
      omega
    rw [essey_v4.Outer.slice.while_0]
    simp only [hlt, essey_v4.Outer.slice.while_0.after, Bool.false_eq_true, ↓reduceIte]
    simp
  | succ k ih =>
    intro out i h
    have hn := n.property
    have hlt : BoundedNat.lt i n = true := by
      apply (bn_lt_iff _ _).mpr
      omega
    have hi1 : (BoundedNat.add i (1 : BoundedNat (2^64))).val = i.val + 1 := by
      show (i.val + 1) % 2^64 = i.val + 1
      exact Nat.mod_eq_of_lt (by omega)
    have hfi : (BoundedNat.add from_ i).val = from_.val + i.val := by
      show (from_.val + i.val) % 2^64 = from_.val + i.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [essey_v4.Outer.slice.while_0]
    simp only [hlt, Prover.Mutation.Mutation.ofLocal, ↓reduceIte]
    rw [ih _ _ (by rw [hi1]; omega)]
    simp [MoveVector.push_back, MoveVector.borrow, hi1, hfi, List.range'_succ]

/-- `slice d from to` is the elements of `d` at places `from` to `to - 1`; a missing place reads as the default. -/
theorem slice_eq (d : List (BoundedNat (2^256))) (from_ to_ : BoundedNat (2^64)) (h : from_.val ≤ to_.val) :
    essey_v4.Outer.slice d from_ to_ =
      (List.range' 0 (to_.val - from_.val)).map (fun j => d.getD (from_.val + j) default) := by
  have hfit : from_.val + (BoundedNat.sub to_ from_).val < 2^64 := by
    show from_.val + (to_.val - from_.val) < 2^64
    have := to_.property
    omega
  have hl := slice_loop d (BoundedNat.sub to_ from_) from_ hfit (to_.val - from_.val) [] (0 : BoundedNat (2^64))
    (by show 0 + (to_.val - from_.val) = to_.val - from_.val; omega)
  show essey_v4.Outer.slice.while_0 [] (0 : BoundedNat (2^64)) d (BoundedNat.sub to_ from_) from_ = _
  rw [hl]
  rfl

theorem inner_digest_correct (c1 : (List (BoundedNat (2^256)))) : essey_v4_digest_specs.Inner.inner_digest_correct c1 := by
  unfold essey_v4_digest_specs.Inner.inner_digest_correct
  intro hreq _
  have hreq' : inner_digest_spec.requires c1 := hreq ▸ rfl
  have hq : BoundedNat.ge (MoveVector.length (BoundedNat (2^256)) c1) (34 : BoundedNat (2^64)) = true := hreq'
  have hge : 34 ≤ c1.length := by
    have h1 : 34 ≤ c1.length % 2^64 := (bn_ge_iff _ _).mp hq
    have := Nat.mod_le c1.length (2^64)
    omega
  clear hreq hreq' hq
  rcases c1 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15, _ | ⟨x16, _ | ⟨x17, _ | ⟨x18, _ | ⟨x19, _ | ⟨x20, _ | ⟨x21, _ | ⟨x22, _ | ⟨x23, _ | ⟨x24, _ | ⟨x25, _ | ⟨x26, _ | ⟨x27, _ | ⟨x28, _ | ⟨x29, _ | ⟨x30, _ | ⟨x31, _ | ⟨x32, _ | ⟨x33, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hge; done)
  have hs1 : essey_v4.Outer.slice (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 :: x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: x32 :: x33 :: rest) (0 : BoundedNat (2^64)) (15 : BoundedNat (2^64)) =
      [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] := by
    rw [slice_eq _ _ _ (by decide)]
    rfl
  have hs2 : essey_v4.Outer.slice (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 :: x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: x32 :: x33 :: rest) (15 : BoundedNat (2^64)) (30 : BoundedNat (2^64)) =
      [x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29] := by
    rw [slice_eq _ _ _ (by decide)]
    rfl
  have hs3 : essey_v4.Outer.slice (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 :: x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: x32 :: x33 :: rest) (30 : BoundedNat (2^64)) (34 : BoundedNat (2^64)) =
      [x30, x31, x32, x33] := by
    rw [slice_eq _ _ _ (by decide)]
    rfl
  have ha : inner_a_input (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 :: x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: x32 :: x33 :: rest) =
      essey_v4.Domains.dom_v4k :: [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] := by
    rw [inner_tag]
    rfl
  have hb : ∀ h : BoundedNat (2^256), inner_b_input h (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 :: x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: x32 :: x33 :: rest) =
      h :: [x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29] := fun _ => rfl
  have hc : ∀ h : BoundedNat (2^256), inner_c_input h (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 :: x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: x32 :: x33 :: rest) =
      h :: [x30, x31, x32, x33] := fun _ => rfl
  have hdig : essey_v4.Outer.inner_digest (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 :: x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: x32 :: x33 :: rest) =
      Poseidon.poseidon_bn254 (inner_c_input (Poseidon.poseidon_bn254 (inner_b_input (Poseidon.poseidon_bn254
        (inner_a_input (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 :: x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: x32 :: x33 :: rest)))
        (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 :: x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: x32 :: x33 :: rest)))
        (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 :: x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: x32 :: x33 :: rest)) := by
    rw [ha, hb, hc]
    unfold essey_v4.Outer.inner_digest
    simp only [hs1, hs2, hs3]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold inner_digest_spec.ensures
  simp only [hdig, ha, hb, hc, Bool.and_eq_true]
  have e0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  refine ⟨⟨(bn_eq_iff _ _).mpr rfl, rfl⟩, ?_⟩
  simp [BoundedNat.eq, MoveVector.borrow, e0]

end essey_v4_digest_specs.Inner_Proofs
export essey_v4_digest_specs.Inner_Proofs (inner_digest_correct)
