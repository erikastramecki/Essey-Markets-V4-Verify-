-- sui-lean:proof-source v1
import essey_v4_digest_specs.Layout

-- sui-lean:obligation-fingerprint v1 name=public_inputs_bytes_correct sha256=7912aa9638d2a942c03ae808398f380e3be0457105072de23c1bdd6dcd532b2e
namespace essey_v4_digest_specs.Layout_Proofs

open essey_v4_digest_specs.Layout

/-- One public input as bytes: what `bcs::to_bytes` gives for a `u256`. -/
noncomputable def word (x : BoundedNat (2^256)) : List (BoundedNat (2^8)) :=
  Bcs.to_bytes (U := TyCode) (BoundedNat (2^256)) x

/-- A word is the 32 little-endian bytes of the number. -/
theorem word_eq (x : BoundedNat (2^256)) : word x = bcsUIntLe 32 x.val := rfl

theorem word_length (x : BoundedNat (2^256)) : (word x).length = 32 := by
  rw [word_eq]
  simp [bcsUIntLe]

/-- The layout of `eight_words`: the first eight words in order. -/
theorem eight_words_eq (a b c d e f g k : BoundedNat (2^256)) (rest : List (BoundedNat (2^256))) :
    eight_words (a :: b :: c :: d :: e :: f :: g :: k :: rest) =
      word a ++ word b ++ word c ++ word d ++ word e ++ word f ++ word g ++ word k := rfl

theorem pop_last (l : List (BoundedNat (2^256))) (x : BoundedNat (2^256)) :
    MoveVector.pop_back (BoundedNat (2^256)) (l ++ [x]) = (x, l) := by
  simp [MoveVector.pop_back]

/-- The loop of `public_inputs_bytes` appends the words of `ys` in order, whatever lies before them. -/
theorem loop_eq (n : BoundedNat (2^64)) : ∀ (ys pre : List (BoundedNat (2^256))) (i : BoundedNat (2^64))
    (acc : List (BoundedNat (2^8))), i.val + ys.length = n.val →
    essey_v4.Digests.public_inputs_bytes.while_0 i acc (pre ++ ys.reverse) n = acc ++ ys.flatMap word := by
  intro ys
  induction ys with
  | nil =>
    intro pre i acc h
    have hlt : BoundedNat.lt i n = false := by
      apply (bn_lt_eq_false_iff _ _).mpr
      simp at h
      omega
    rw [essey_v4.Digests.public_inputs_bytes.while_0]
    simp [hlt, essey_v4.Digests.public_inputs_bytes.while_0.after]
  | cons y ys ih =>
    intro pre i acc h
    have hn := n.property
    have hlt : BoundedNat.lt i n = true := by
      apply (bn_lt_iff _ _).mpr
      simp at h
      omega
    have hrev : pre ++ (y :: ys).reverse = (pre ++ ys.reverse) ++ [y] := by simp
    have hadd : (BoundedNat.add i (1 : BoundedNat (2^64))).val = (i.val + 1) % 2^64 := rfl
    have hnext : (BoundedNat.add i (1 : BoundedNat (2^64))).val + ys.length = n.val := by
      simp at h
      rw [hadd, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [essey_v4.Digests.public_inputs_bytes.while_0]
    simp only [hlt, hrev, Prover.Mutation.Mutation.ofLocal, pop_last, ↓reduceIte]
    rw [ih pre _ _ hnext]
    simp [word, MoveVector.append, List.append_assoc]

/-- D6: for a vector that starts with eight words the result is those words in order. -/
theorem public_inputs_bytes_eq (a b c d e f g k : BoundedNat (2^256)) (rest : List (BoundedNat (2^256)))
    (h : MoveVector.length (BoundedNat (2^256)) (a :: b :: c :: d :: e :: f :: g :: k :: rest) =
      (8 : BoundedNat (2^64))) :
    essey_v4.Digests.public_inputs_bytes (a :: b :: c :: d :: e :: f :: g :: k :: rest) =
      word a ++ word b ++ word c ++ word d ++ word e ++ word f ++ word g ++ word k := by
  unfold essey_v4.Digests.public_inputs_bytes
  have hrevlen : MoveVector.length (BoundedNat (2^256))
      (MoveVector.reverse (BoundedNat (2^256)) (a :: b :: c :: d :: e :: f :: g :: k :: rest)) =
      (8 : BoundedNat (2^64)) := by
    rw [← h]
    apply BoundedNat.ext
    simp [MoveVector.length, MoveVector.reverse]
  have hrev : MoveVector.reverse (BoundedNat (2^256)) (a :: b :: c :: d :: e :: f :: g :: k :: rest) =
      rest.reverse ++ [a, b, c, d, e, f, g, k].reverse := by
    simp [MoveVector.reverse]
  simp only [Prover.Mutation.Mutation.ofLocal, h, bn_eq_refl, hrevlen, ↓reduceIte]
  rw [hrev, loop_eq (8 : BoundedNat (2^64)) [a, b, c, d, e, f, g, k] rest.reverse _ _ rfl]
  simp [List.append_assoc]

set_option maxRecDepth 16384 in
theorem public_inputs_bytes_correct (xs : (List (BoundedNat (2^256)))) : essey_v4_digest_specs.Layout.public_inputs_bytes_correct xs := by
  unfold essey_v4_digest_specs.Layout.public_inputs_bytes_correct
  intro hna
  have hlen : BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) xs) (8 : BoundedNat (2^64)) = true := by
    cases hc : BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) xs) (8 : BoundedNat (2^64))
    · exfalso
      apply hna
      unfold essey_v4.Digests.public_inputs_bytes.aborts
      simp only [hc]
      rfl
    · rfl
  have h8 : xs.length % 2^64 = 8 := (bn_eq_iff _ _).mp hlen
  have hge : 8 ≤ xs.length := by
    have := Nat.mod_le xs.length (2^64)
    omega
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨k, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hge; done)
  have heq := public_inputs_bytes_eq a b c d e f g k rest ((bn_eq_iff_eq _ _).mp hlen)
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold public_inputs_bytes_spec.ensures
  simp only [heq, eight_words_eq, hlen, Bool.and_eq_true, beq_self_eq_true, true_and]
  apply (bn_eq_iff _ _).mpr
  simp [MoveVector.length, word_length]
  rfl

end essey_v4_digest_specs.Layout_Proofs
export essey_v4_digest_specs.Layout_Proofs (public_inputs_bytes_correct)
