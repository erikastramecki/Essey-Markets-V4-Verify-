-- True statement, real `native_decide`, but the alias's value is a constructor, not the literal the generator writes.
structure BoundedNat (bound : Nat) where
  val : Nat
  property : val < bound

opaque large_uint_u64_100 : BoundedNat (2^64) := ⟨100, by decide⟩

theorem large_uint_u64_100_val : large_uint_u64_100.val = 100 := by
  native_decide
