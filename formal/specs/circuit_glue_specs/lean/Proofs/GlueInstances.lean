import Proofs.GluePiece
import Proofs.GlueGenLoanAction
import Proofs.GlueGenJs4c
import Proofs.GlueGenFeeLane

/-! The composition lemma instantiated on the generated cuts of `LoanAction(20)`, `JS4C(20)` and `FeeLane`
(`formal/circuits/glue-lean.py`). A node's constraints are any predicate for a component instance, and `x = rhs` for a
template-level `<==` signal, whose right side reads only its wires. The one hypothesis left is `TemplatesSafe`: every
component instance is `PieceSafe`. GLUE.md §3-§5 and ARG-GLUE-2-SIX.md say which evidence carries each template;
the field-level proofs in this package are listed in `FORMAL-REPORT.md` (P1-3). -/
namespace Proofs.GlueInstances

open Proofs.GluePiece

structure Sem (V : Type) (m : Nat) (nodes : List Node) where
  holds : Nat → (Nat → V) → Prop
  rhs : Nat → (Nat → V) → V
  let_holds : ∀ k (hk : k < nodes.length) σ, nodes[k].kind = "<==" → (holds k σ ↔ σ (m + k) = rhs k σ)
  let_reads : ∀ k (hk : k < nodes.length), nodes[k].kind = "<==" →
    ∀ σ τ : Nat → V, (∀ w ∈ nodes[k].reads, σ w = τ w) → rhs k σ = rhs k τ

def TemplatesSafe {V : Type} {m : Nat} {nodes : List Node} (S : Sem V m nodes) : Prop :=
  ∀ k (hk : k < nodes.length), nodes[k].kind ≠ "<==" → PieceSafe (S.holds k) nodes[k].reads (m + k)

theorem det_of_cut {V : Type} {m : Nat} {nodes : List Node} (hcut : CutOk m nodes = true) (S : Sem V m nodes)
    (hT : TemplatesSafe S) (σ τ : Nat → V) (hσ : ∀ k, k < nodes.length → S.holds k σ)
    (hτ : ∀ k, k < nodes.length → S.holds k τ) (hin : ∀ w, w < m → σ w = τ w) :
    ∀ w, w < m + nodes.length → σ w = τ w := by
  refine compose_piece_safe m nodes S.holds hcut (fun k hk => ?_) σ τ hσ hτ hin
  by_cases hl : nodes[k].kind = "<=="
  · intro σ τ hs ht hr
    exact let_safe _ _ (S.rhs k) (S.let_reads k hk hl) σ τ ((S.let_holds k hk σ hl).mp hs)
      ((S.let_holds k hk τ hl).mp ht) hr
  · exact hT k hk hl

/-- The wire of a named node: `m + index`. -/
def wireOf (m : Nat) (nodes : List Node) (name : String) : Option Nat :=
  (nodes.findIdx? (·.name == name)).map (m + ·)

def inputWire (ins : List String) (name : String) : Option Nat := ins.findIdx? (· == name)

/-- Every listed output is a node of the cut, so `det_of_cut` covers it. -/
def outputsCovered (m : Nat) (nodes : List Node) (outs : List String) : Bool :=
  outs.all fun o => match wireOf m nodes o with
    | some w => decide (w < m + nodes.length)
    | none => false

theorem det_outputs {V : Type} {m : Nat} {nodes : List Node} (hcut : CutOk m nodes = true)
    (outs : List String) (hcov : outputsCovered m nodes outs = true) (S : Sem V m nodes) (hT : TemplatesSafe S)
    (σ τ : Nat → V) (hσ : ∀ k, k < nodes.length → S.holds k σ) (hτ : ∀ k, k < nodes.length → S.holds k τ)
    (hin : ∀ w, w < m → σ w = τ w) : ∀ o ∈ outs, ∀ w, wireOf m nodes o = some w → σ w = τ w := by
  intro o ho w hw
  simp only [outputsCovered, List.all_eq_true] at hcov
  have := hcov o ho
  rw [hw] at this
  exact det_of_cut hcut S hT σ τ hσ hτ hin w (by simpa using this)

namespace LoanAction
open Proofs.GlueGen.LoanAction

abbrev m : Nat := mainInputs.length

theorem cut : CutOk m nodes = true := by decide +kernel

theorem outputs_covered : outputsCovered m nodes outputs = true := by decide +kernel

/-- The 8 public signals (`loan_action.circom:25`, Sui's Groth16 cap): the six outputs and `stRoot`, `imtRoot`. -/
theorem public_signals : outputs.length + publicInputs.length = 8 ∧ publicInputs = ["stRoot", "imtRoot"] := by
  decide +kernel

/-- `imtRoot` (#582) is a main input, and the cut wires it into `SpentGap`'s `root` port and nowhere else
(`loan_action.circom:1175, 1189`); its other use, `(1 - sKREAD) * imtRoot === 0` (:1181), is a check (G4). -/
theorem imtRoot_bound : inputWire mainInputs "imtRoot" = some 123 ∧
    (nodes.filter fun n => n.reads.contains 123).map (·.name) = ["gap"] ∧
    nodes.any (fun n => n.name == "gap" && n.kind == "SpentGap" && n.ports.contains ("root", [123])) = true := by
  decide +kernel

/-- The two `DivRem` instances read `q`/`r` main inputs and a constant `den` (`loan_action.circom:704-708, 726-730`):
`GlueBits.divrem_unique` makes those inputs the quotient and remainder of `num`. -/
theorem divrem_sites : (nodes.filter (·.kind == "DivRem")).map (·.name) = ["divT", "divK"] := by decide +kernel

/-- **loan_action_det**: two assignments of `LoanAction(20)` that satisfy every node and agree on the 129 main
inputs (public and private, as Picus asks) agree on the six public outputs. -/
theorem loan_action_det {V : Type} (S : Sem V m nodes) (hT : TemplatesSafe S) (σ τ : Nat → V)
    (hσ : ∀ k, k < nodes.length → S.holds k σ) (hτ : ∀ k, k < nodes.length → S.holds k τ)
    (hin : ∀ w, w < m → σ w = τ w) : ∀ o ∈ outputs, ∀ w, wireOf m nodes o = some w → σ w = τ w :=
  det_outputs cut outputs outputs_covered S hT σ τ hσ hτ hin

end LoanAction

namespace Js4c
open Proofs.GlueGen.Js4c

abbrev m : Nat := mainInputs.length

theorem cut : CutOk m nodes = true := by decide +kernel

theorem outputs_covered : outputsCovered m nodes outputs = true := by decide +kernel

/-- Conservation and nullifiers sit in `JoinSplitC` (`js`), the cap check in `CapParams`, `CapStep`, `CapState` and
`CapNul`, the fee in `FeeLane` (`js4c.circom:131-174, 210-255`); all are nodes of the cut. -/
theorem pieces : ["js", "lim", "step", "old", "next", "oldNul", "cap", "lane"].all
    (fun p => nodes.any (·.name == p)) = true := by decide +kernel

/-- **js4c_det**: the five public outputs of `JS4C(20)` are a function of its main inputs. -/
theorem js4c_det {V : Type} (S : Sem V m nodes) (hT : TemplatesSafe S) (σ τ : Nat → V)
    (hσ : ∀ k, k < nodes.length → S.holds k σ) (hτ : ∀ k, k < nodes.length → S.holds k τ)
    (hin : ∀ w, w < m → σ w = τ w) : ∀ o ∈ outputs, ∀ w, wireOf m nodes o = some w → σ w = τ w :=
  det_outputs cut outputs outputs_covered S hT σ τ hσ hτ hin

end Js4c

namespace FeeLane
open Proofs.GlueGen.FeeLane

abbrev m : Nat := mainInputs.length

theorem cut : CutOk m nodes = true := by decide +kernel

theorem outputs_covered : outputsCovered m nodes outputs = true := by decide +kernel

/-- **fee_lane_unique** (ARG-GLUE-2-SIX.md §6.6): `fee`, `fee_note`, `ephX`, `ephY` and `fee_ct` are a function of
`FeeLane`'s inputs once its instances (`EcdhBlind`, `DivRem(64)`, `Num2Bits`, the comparators, `IsZero`, Poseidon)
are `PieceSafe`. -/
theorem fee_lane_unique {V : Type} (S : Sem V m nodes) (hT : TemplatesSafe S) (σ τ : Nat → V)
    (hσ : ∀ k, k < nodes.length → S.holds k σ) (hτ : ∀ k, k < nodes.length → S.holds k τ)
    (hin : ∀ w, w < m → σ w = τ w) : ∀ o ∈ outputs, ∀ w, wireOf m nodes o = some w → σ w = τ w :=
  det_outputs cut outputs outputs_covered S hT σ τ hσ hτ hin

end FeeLane

end Proofs.GlueInstances
