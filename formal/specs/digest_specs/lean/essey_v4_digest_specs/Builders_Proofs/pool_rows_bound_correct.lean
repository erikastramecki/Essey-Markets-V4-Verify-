-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=pool_rows_bound_correct sha256=1614a57cab49335cf285fd131a3ebaab281bccccb8deba3a36b1d35c3f7f7d0b
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

/-- D3 for `pool_rows`: the hash input determines the tag, the root, the first two nullifiers and the first
four leaves. -/
theorem pool_rows_input_inj (tag root : BoundedNat (2^256)) (nulls leaves : List (BoundedNat (2^256)))
    (tag2 root2 : BoundedNat (2^256)) (nulls2 leaves2 : List (BoundedNat (2^256)))
    (h : pool_rows_input tag root nulls leaves = pool_rows_input tag2 root2 nulls2 leaves2) :
    tag = tag2 ∧ root = root2 ∧
      MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)) =
        MoveVector.borrow (BoundedNat (2^256)) nulls2 (0 : BoundedNat (2^64)) ∧
      MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64)) =
        MoveVector.borrow (BoundedNat (2^256)) nulls2 (1 : BoundedNat (2^64)) ∧
      MoveVector.borrow (BoundedNat (2^256)) leaves (0 : BoundedNat (2^64)) =
        MoveVector.borrow (BoundedNat (2^256)) leaves2 (0 : BoundedNat (2^64)) ∧
      MoveVector.borrow (BoundedNat (2^256)) leaves (1 : BoundedNat (2^64)) =
        MoveVector.borrow (BoundedNat (2^256)) leaves2 (1 : BoundedNat (2^64)) ∧
      MoveVector.borrow (BoundedNat (2^256)) leaves (2 : BoundedNat (2^64)) =
        MoveVector.borrow (BoundedNat (2^256)) leaves2 (2 : BoundedNat (2^64)) ∧
      MoveVector.borrow (BoundedNat (2^256)) leaves (3 : BoundedNat (2^64)) =
        MoveVector.borrow (BoundedNat (2^256)) leaves2 (3 : BoundedNat (2^64)) := by
  have h' : [tag, root, MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves (0 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves (1 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves (2 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves (3 : BoundedNat (2^64))] =
      [tag2, root2, MoveVector.borrow (BoundedNat (2^256)) nulls2 (0 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) nulls2 (1 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves2 (0 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves2 (1 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves2 (2 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves2 (3 : BoundedNat (2^64))] := h
  simp only [List.cons.injEq, and_true] at h'
  exact h'

theorem pool_rows_bound_correct (tag : BoundedNat (2^256)) (root : BoundedNat (2^256)) (nulls : (List (BoundedNat (2^256)))) (leaves : (List (BoundedNat (2^256)))) (tag2 : BoundedNat (2^256)) (root2 : BoundedNat (2^256)) (nulls2 : (List (BoundedNat (2^256)))) (leaves2 : (List (BoundedNat (2^256)))) : essey_v4_digest_specs.Builders.pool_rows_bound_correct tag root nulls leaves tag2 root2 nulls2 leaves2 := by
  unfold essey_v4_digest_specs.Builders.pool_rows_bound_correct pool_rows_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := pool_rows_input_inj _ _ _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  subst h1 h2
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold pool_rows_bound_spec.ensures
  dsimp only
  rw [h3, h4, h5, h6, h7, h8]
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (pool_rows_bound_correct)
