-- sui-lean:proof-source v1
import essey_v4_digest_specs.Pool_builders

-- sui-lean:obligation-fingerprint v1 name=pack_correct sha256=db816457c495064891b7d31e484d697c1ef932c3aebdf3f585e58361b0f974ec
namespace essey_v4_digest_specs.Pool_builders_Proofs

open essey_v4_digest_specs.Pool_builders

/-- One word as bytes: what `bcs::to_bytes` gives for a `u256`. -/
noncomputable def word (x : BoundedNat (2^256)) : List (BoundedNat (2^8)) :=
  Bcs.to_bytes (U := TyCode) (BoundedNat (2^256)) x

/-- A word is the 32 little-endian bytes of the number. -/
theorem word_eq (x : BoundedNat (2^256)) : word x = bcsUIntLe 32 x.val := rfl

theorem word_length (x : BoundedNat (2^256)) : (word x).length = 32 := by
  rw [word_eq]
  simp [bcsUIntLe]

/-- The layout of `three_words` and of `five_words`: the first words in order. -/
theorem three_words_eq (a b c : BoundedNat (2^256)) (rest : List (BoundedNat (2^256))) :
    three_words (a :: b :: c :: rest) = word a ++ word b ++ word c := rfl

theorem five_words_eq (a b c d e : BoundedNat (2^256)) (rest : List (BoundedNat (2^256))) :
    five_words (a :: b :: c :: d :: e :: rest) = word a ++ word b ++ word c ++ word d ++ word e := rfl

/-- The loop of `pack` appends the words of `mid` in order. `mid` runs from the loop counter to the length the
loop compares against, `pre` is what the loop has passed and `post` is never read. -/
theorem pack_loop : ∀ (mid pre post : List (BoundedNat (2^256))) (acc : List (BoundedNat (2^8))) (i : BoundedNat (2^64)),
    i.val = pre.length → (pre ++ mid ++ post).length % 2^64 = pre.length + mid.length →
    essey_v4_pool.Pool.pack.while_0 i acc (pre ++ mid ++ post) = acc ++ mid.flatMap word := by
  intro mid
  induction mid with
  | nil =>
    intro pre post acc i hi hlen
    have hlt : BoundedNat.lt i (MoveVector.length (BoundedNat (2^256)) (pre ++ [] ++ post)) = false := by
      apply (bn_lt_eq_false_iff _ _).mpr
      show ¬ i.val < (pre ++ [] ++ post).length % 2^64
      rw [hlen, hi]
      simp
    rw [essey_v4_pool.Pool.pack.while_0]
    simp only [hlt, essey_v4_pool.Pool.pack.while_0.after, Bool.false_eq_true, ↓reduceIte]
    simp
  | cons y ys ih =>
    intro pre post acc i hi hlen
    have hfit : pre.length + (ys.length + 1) < 2^64 := by
      have := Nat.mod_lt (pre ++ y :: ys ++ post).length (show 0 < 2^64 by decide)
      rw [hlen] at this
      simpa using this
    have hlt : BoundedNat.lt i (MoveVector.length (BoundedNat (2^256)) (pre ++ y :: ys ++ post)) = true := by
      apply (bn_lt_iff _ _).mpr
      show i.val < (pre ++ y :: ys ++ post).length % 2^64
      rw [hlen, hi]
      simp
    have hborrow : MoveVector.borrow (BoundedNat (2^256)) (pre ++ y :: ys ++ post) i = y := by
      show (pre ++ y :: ys ++ post).getD i.val default = y
      rw [hi]
      simp
    have hnext : (BoundedNat.add i (1 : BoundedNat (2^64))).val = (pre ++ [y]).length := by
      show (i.val + 1) % 2^64 = (pre ++ [y]).length
      rw [hi, Nat.mod_eq_of_lt (by omega)]
      simp
    have hsplit : pre ++ y :: ys ++ post = (pre ++ [y]) ++ ys ++ post := by simp
    have hlen' : ((pre ++ [y]) ++ ys ++ post).length % 2^64 = (pre ++ [y]).length + ys.length := by
      rw [← hsplit, hlen]
      simp
      omega
    rw [essey_v4_pool.Pool.pack.while_0]
    simp only [hlt, hborrow, Prover.Mutation.Mutation.ofLocal, ↓reduceIte]
    rw [hsplit, ih (pre ++ [y]) post _ _ hnext hlen']
    simp [word, MoveVector.append, List.append_assoc]

/-- D6 for every length: `pack` is the words of its argument in order, 32 bytes each. A Move vector is shorter
than `2^64`. -/
theorem pack_eq (xs : List (BoundedNat (2^256))) (h : xs.length < 2^64) :
    essey_v4_pool.Pool.pack xs = xs.flatMap word := by
  have hp := pack_loop xs [] [] [] (0 : BoundedNat (2^64)) rfl (by simpa using Nat.mod_eq_of_lt h)
  unfold essey_v4_pool.Pool.pack
  simpa using hp

theorem pack_correct (xs : (List (BoundedNat (2^256)))) : essey_v4_digest_specs.Pool_builders.pack_correct xs := by
  unfold essey_v4_digest_specs.Pool_builders.pack_correct
  intro _
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold pack_spec.ensures
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · cases c3 : BoundedNat.neq (MoveVector.length (BoundedNat (2^256)) xs) (3 : BoundedNat (2^64))
    case true => simp
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hv : xs.length % 2^64 = 3 := (bn_neq_eq_false_iff _ _).mp c3
    have hge : 3 ≤ xs.length := by
      have := Nat.mod_le xs.length (2^64)
      omega
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    all_goals try (simp at hge; done)
    have hp := pack_loop [a, b, c] [] rest [] (0 : BoundedNat (2^64)) rfl hv
    have hpack : essey_v4_pool.Pool.pack (a :: b :: c :: rest) = three_words (a :: b :: c :: rest) := by
      rw [three_words_eq]
      unfold essey_v4_pool.Pool.pack
      rw [show a :: b :: c :: rest = [] ++ [a, b, c] ++ rest from rfl, hp]
      simp [List.append_assoc]
    rw [hpack]
    exact beq_self_eq_true _
  · cases c5 : BoundedNat.neq (MoveVector.length (BoundedNat (2^256)) xs) (5 : BoundedNat (2^64))
    case true => simp
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hv : xs.length % 2^64 = 5 := (bn_neq_eq_false_iff _ _).mp c5
    have hge : 5 ≤ xs.length := by
      have := Nat.mod_le xs.length (2^64)
      omega
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
    all_goals try (simp at hge; done)
    have hp := pack_loop [a, b, c, d, e] [] rest [] (0 : BoundedNat (2^64)) rfl hv
    have hpack : essey_v4_pool.Pool.pack (a :: b :: c :: d :: e :: rest) = five_words (a :: b :: c :: d :: e :: rest) := by
      rw [five_words_eq]
      unfold essey_v4_pool.Pool.pack
      rw [show a :: b :: c :: d :: e :: rest = [] ++ [a, b, c, d, e] ++ rest from rfl, hp]
      simp [List.append_assoc]
    rw [hpack]
    exact beq_self_eq_true _

end essey_v4_digest_specs.Pool_builders_Proofs
export essey_v4_digest_specs.Pool_builders_Proofs (pack_correct)
