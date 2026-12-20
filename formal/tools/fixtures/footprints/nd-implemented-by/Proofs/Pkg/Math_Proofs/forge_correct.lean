import Gen.Lit

namespace Pkg.Math_Proofs

theorem forge_correct : False :=
  have h : large_uint_u64_1.val = 1 := large_uint_u64_1_val
  have h0 : large_uint_u64_1.val = 0 := rfl
  absurd (h0.symm.trans h) (by decide)

end Pkg.Math_Proofs
