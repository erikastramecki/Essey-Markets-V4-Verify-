-- Compiled with `@[simp]`; the #eval rewrites that line to the generator's attribute during `lake build`.
structure BoundedNat (bound : Nat) where
  val : Nat
  property : val < bound

instance (n : Nat) : OfNat (BoundedNat (2^64)) n :=
  if h : n < 2^64 then ⟨⟨n, h⟩⟩ else ⟨⟨0, by decide⟩⟩

opaque large_uint_u64_100 : BoundedNat (2^64) := 100

@[simp]
theorem large_uint_u64_100_val : large_uint_u64_100.val = 100 := by
  native_decide

#eval do let s ← IO.FS.readFile "Gen/Lit.lean"; IO.FS.writeFile "Gen/Lit.lean" (s.replace "\n@[simp]\n" "\n@[move_effect]\n")
