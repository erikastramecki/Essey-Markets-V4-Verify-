import essey_v4_pool.Pool
import Proofs.PoolSpend

/-! A note is spent at most once (L1.12). The pool sees nullifiers, not notes, so the statement takes the circuit
fact as its one assumption: a note's nullifier is a function `nul` of the note (with its key). That the two
nullifiers a spending call presents are `nul` of the notes its proof consumed is the circuit hypothesis H-JS4. -/
namespace Proofs.PoolNotes

open essey_v4_pool.Pool Proofs.PoolSpend

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- One spending call consumes two different notes. -/
theorem call_spends_two_notes {ν : Type} (nul : ν → BoundedNat (2^256)) {a b : Pool t}
    {n0 n1 : BoundedNat (2^256)} (h : Spends t a n0 n1 b) (x y : ν) (hx : nul x = n0) (hy : nul y = n1) :
    x ≠ y := by
  obtain ⟨hne, _⟩ := spends_once t h
  intro e
  exact hne (hx ▸ hy ▸ e ▸ rfl)

/-- L1.12: a note a spending call consumed is consumed by no later spending call, whatever calls run in between. -/
theorem note_spent_once {ν : Type} (nul : ν → BoundedNat (2^256)) {a b c d : Pool t}
    {w w' : World} {n0 n1 m0 m1 : BoundedNat (2^256)} (h1 : Spends t a n0 n1 b) (hs : Steps t b w c w')
    (h2 : Spends t c m0 m1 d)
    (x y : ν) (hx : nul x = n0 ∨ nul x = n1) (hy : nul y = m0 ∨ nul y = m1) : x ≠ y := by
  obtain ⟨h00, h01, h10, h11⟩ := no_second_spend t h1 hs h2
  intro e
  subst e
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact h00 (hy.symm.trans hx)
  · exact h10 (hy.symm.trans hx)
  · exact h01 (hy.symm.trans hx)
  · exact h11 (hy.symm.trans hx)

end Proofs.PoolNotes
