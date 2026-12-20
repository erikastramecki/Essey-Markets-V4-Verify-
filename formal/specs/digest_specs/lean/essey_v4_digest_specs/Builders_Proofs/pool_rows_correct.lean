-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=pool_rows_correct sha256=270b170b1d3022ccb656a4a9f59c3b4639ec13f99000d241db3c602f185ae79b
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

/-- The hash input of `digests::pool_rows`, element by element. The tag is the caller's. -/
theorem pool_rows_input_eq (tag root : BoundedNat (2^256)) (nulls leaves : List (BoundedNat (2^256))) :
    pool_rows_input tag root nulls leaves =
      [tag, root, MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves (0 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves (1 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves (2 : BoundedNat (2^64)),
        MoveVector.borrow (BoundedNat (2^256)) leaves (3 : BoundedNat (2^64))] := rfl

theorem pool_rows_correct (tag : BoundedNat (2^256)) (root : BoundedNat (2^256)) (nulls : (List (BoundedNat (2^256)))) (leaves : (List (BoundedNat (2^256)))) : essey_v4_digest_specs.Builders.pool_rows_correct tag root nulls leaves := by
  unfold essey_v4_digest_specs.Builders.pool_rows_correct
  intro hna
  have hlen : (if BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) nulls) (2 : BoundedNat (2^64)) = true
      then BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) leaves) (4 : BoundedNat (2^64))
      else false) = true := by
    cases hc : (if BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) nulls) (2 : BoundedNat (2^64)) = true
      then BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) leaves) (4 : BoundedNat (2^64))
      else false)
    · exfalso
      apply hna
      unfold essey_v4.Digests.pool_rows.aborts
      simp only [hc]
      rfl
    · rfl
  have hn : BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) nulls) (2 : BoundedNat (2^64)) = true := by
    cases hc : BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) nulls) (2 : BoundedNat (2^64))
    · rw [hc] at hlen
      simp at hlen
    · rfl
  have hl : BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) leaves) (4 : BoundedNat (2^64)) = true := by
    rw [hn] at hlen
    exact hlen
  have hdig : essey_v4.Digests.pool_rows tag root nulls leaves =
      Poseidon.poseidon_bn254 (pool_rows_input tag root nulls leaves) := by
    rw [pool_rows_input_eq]
    unfold essey_v4.Digests.pool_rows
    simp only [hn, hl]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold pool_rows_spec.ensures
  simp only [hdig, pool_rows_input_eq, hn, hl, Bool.and_eq_true]
  exact ⟨⟨⟨rfl, (bn_eq_iff _ _).mpr rfl⟩, rfl⟩, (bn_eq_iff _ _).mpr rfl⟩

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (pool_rows_correct)
