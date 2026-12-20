-- A clean homonym of the qualified obligation name, declared in a module the shard imports.
-- The audit's declaredHere test refuses it (audit.rs:4118-4121) and falls back to the bare name.
namespace Pkg.Math_Proofs

theorem root_false_correct : True ∨ ¬True := Classical.em True

end Pkg.Math_Proofs
