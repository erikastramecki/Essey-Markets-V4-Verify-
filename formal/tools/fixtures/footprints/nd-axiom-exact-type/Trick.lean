-- Review r1 MEDIUM-1 fixture. Same placement as nd-false-eq/Trick.lean. The decided proposition is false.
-- theorem large_uint_u64_1_val : large_uint_u64_1.val = 1 := by native_decide
structure BoundedNat (bound : Nat) where
  val : Nat
  property : val < bound

def large_uint_u64_1 : BoundedNat (2^64) := ⟨0, by decide⟩

def large_uint_u64_1_val : Nat := 0

axiom large_uint_u64_1_val._native.native_decide.ax_1_1 : decide (large_uint_u64_1.val = 1) = true
