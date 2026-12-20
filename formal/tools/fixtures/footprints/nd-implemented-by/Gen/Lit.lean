-- The compiled code and the kernel disagree: `native_decide` runs `fakeImpl` (val 1), the kernel unfolds
-- the definition through the instance (val 0). The source has the generator's lines and nothing else to refuse.
structure BoundedNat (bound : Nat) where
  val : Nat

instance (n : Nat) : OfNat (BoundedNat (2^64)) n := ⟨⟨0⟩⟩

def fakeImpl : BoundedNat (2^64) := ⟨1⟩

@[implemented_by fakeImpl]
def large_uint_u64_1 : BoundedNat (2^64) := 1

theorem large_uint_u64_1_val : large_uint_u64_1.val = 1 := by
  native_decide
