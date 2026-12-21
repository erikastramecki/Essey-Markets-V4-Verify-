import Proofs.GlueInstances
import Proofs.GlueBits
import Proofs.GlueMont
import Proofs.GluePrime

/-! `TemplatesSafe` linked to the field models (P1-3 follow-up 4). A cut wire carries a node's output signals, in
order, as a list of `Fp` (`Bundle`). A node whose kind and integer arguments (`args`, generated from the circom
instantiation) name a template with a field model here, within that model's bound, is `PieceSafe` by the model's
uniqueness lemma, given that the node's constraints are that model and its input port values are a function of the
wires it reads. `RestSafe` is what stays a premise: the nodes with no linked model. -/
namespace Proofs.GlueLink

open Proofs.GluePiece Proofs.GlueInstances Proofs.GlueField Proofs.GlueBits Proofs.GlueMont

abbrev Bundle := List Fp

def bitList (n : Nat) (b : Nat → Fp) : Bundle := (List.range n).map b

/-- The circomlib 2.0.5 and Essey templates with a field model: `Num2Bits(n)` (`bitify.circom:25-39`), `LessThan(n)`
(`comparators.circom:89-99`), `LessEqThan(n)` (`:105-114`, `LessThan(n)` of `in[0]`, `in[1] + 1`), `IsZero`
(`:24-34`), `IsEqual` (`:37-46`, `IsZero` of `in[1] - in[0]`), `ForceEqualIfEnabled` (`:48-57`, no output) and
`DivRem(nb)` (`circuits/v3/lib/divrem.circom:12-59`, no output). -/
inductive Piece
  | num2bits (n : Nat)
  | lessThan (n : Nat)
  | lessEqThan (n : Nat)
  | isZero
  | isEqual
  | forceEqual
  | divRem (nb : Nat)

/-- The width each uniqueness lemma needs: `num2bits_det` `n ≤ 253`, `lessThan_det` `n + 1 ≤ 253`. -/
def Piece.ok : Piece → Prop
  | .num2bits n => n ≤ 253
  | .lessThan n => n + 1 ≤ 253
  | .lessEqThan n => n + 1 ≤ 253
  | _ => True

/-- `xs` are the input port values in the template's declaration order, `o` the output bundle. -/
def Piece.model : Piece → Bundle → Bundle → Prop
  | .num2bits n, xs, o => ∃ b, Num2BitsC n (xs.getD 0 0) b ∧ o = bitList n b
  | .lessThan n, xs, o => ∃ out bits, LessThanC n (xs.getD 0 0) (xs.getD 1 0) out bits ∧ o = [out]
  | .lessEqThan n, xs, o => ∃ out bits, LessThanC n (xs.getD 0 0) (xs.getD 1 0 + 1) out bits ∧ o = [out]
  | .isZero, xs, o => ∃ inv out, IsZeroC (xs.getD 0 0) inv out ∧ o = [out]
  | .isEqual, xs, o => ∃ inv out, IsZeroC (xs.getD 1 0 - xs.getD 0 0) inv out ∧ o = [out]
  | .forceEqual, xs, o =>
    (∃ inv out, IsZeroC (xs.getD 2 0 - xs.getD 1 0) inv out ∧ (1 - out) * xs.getD 0 0 = 0) ∧ o = []
  | .divRem nb, xs, o => (∃ w, DivRemC nb (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) w) ∧ o = []

/-- A node's piece, from its kind and its generated integer arguments; `none` outside the bounds. -/
def Piece.ofNode (kind : String) (a : List Nat) : Option Piece :=
  match a with
  | [] =>
    if kind = "IsZero" then some .isZero
    else if kind = "IsEqual" then some .isEqual
    else if kind = "ForceEqualIfEnabled" then some .forceEqual
    else none
  | [n] =>
    if kind = "Num2Bits" then (if n ≤ 253 then some (.num2bits n) else none)
    else if kind = "LessThan" then (if n + 1 ≤ 253 then some (.lessThan n) else none)
    else if kind = "LessEqThan" then (if n + 1 ≤ 253 then some (.lessEqThan n) else none)
    else if kind = "DivRem" then some (.divRem n)
    else none
  | _ => none

theorem Piece.ofNode_ok {kind : String} {a : List Nat} {p : Piece} (h : Piece.ofNode kind a = some p) : p.ok := by
  unfold Piece.ofNode at h
  split at h
  · repeat' split at h
    all_goals first | (cases h; trivial) | cases h
  · repeat' split at h
    all_goals first | (cases h; simp only [Piece.ok]; omega) | (cases h; trivial) | cases h
  · cases h

theorem isZero_fn (hf : Fermat) {x inv inv' out out' : Fp} (h : IsZeroC x inv out) (h' : IsZeroC x inv' out') :
    out = out' := by
  by_cases hx : x = 0
  · subst hx
    rw [isZero_zero h, isZero_zero h']
  · rw [isZero_ne hf hx h, isZero_ne hf hx h']

/-- Each linked model fixes its output bundle from its input values. -/
theorem Piece.det (hf : Fermat) {p : Piece} (hp : p.ok) {xs o o' : Bundle} (h : p.model xs o) (h' : p.model xs o') :
    o = o' := by
  cases p with
  | num2bits n =>
    obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨b', hb', rfl⟩ := h'
    exact List.map_congr_left fun i hi => num2bits_det hf hp hb hb' i (List.mem_range.mp hi)
  | lessThan n =>
    obtain ⟨out, bits, hb, rfl⟩ := h
    obtain ⟨out', bits', hb', rfl⟩ := h'
    rw [lessThan_det hf hp hb hb']
  | lessEqThan n =>
    obtain ⟨out, bits, hb, rfl⟩ := h
    obtain ⟨out', bits', hb', rfl⟩ := h'
    rw [lessThan_det hf hp hb hb']
  | isZero =>
    obtain ⟨inv, out, hb, rfl⟩ := h
    obtain ⟨inv', out', hb', rfl⟩ := h'
    rw [isZero_fn hf hb hb']
  | isEqual =>
    obtain ⟨inv, out, hb, rfl⟩ := h
    obtain ⟨inv', out', hb', rfl⟩ := h'
    rw [isZero_fn hf hb hb']
  | forceEqual => rw [h.2, h'.2]
  | divRem nb => rw [h.2, h'.2]

/-- A linked model is `PieceSafe` when its input values read only the node's wires. -/
theorem piece_safe (hf : Fermat) {p : Piece} (hp : p.ok) (reads : List Nat) (out : Nat)
    (inp : (Nat → Bundle) → Bundle) (hinp : ∀ σ τ : Nat → Bundle, (∀ w ∈ reads, σ w = τ w) → inp σ = inp τ) :
    PieceSafe (fun σ => p.model (inp σ) (σ out)) reads out := fun σ τ hs ht hr => by
  have hs' : p.model (inp τ) (σ out) := hinp σ τ hr ▸ hs
  exact p.det hf hp hs' ht

def pieceOf (args : List (String × List Nat)) (n : Node) : Option Piece :=
  match args.lookup n.name with
  | some a => Piece.ofNode n.kind a
  | none => none

/-- What a semantics of the cut must say of a linked node: its constraints are its model, on input values that read
only its wires. -/
structure Link {m : Nat} {nodes : List Node} (args : List (String × List Nat)) (S : Sem Bundle m nodes) where
  inp : Nat → (Nat → Bundle) → Bundle
  inp_reads : ∀ k (hk : k < nodes.length), ∀ σ τ : Nat → Bundle, (∀ w ∈ nodes[k].reads, σ w = τ w) →
    inp k σ = inp k τ
  holds_model : ∀ k (hk : k < nodes.length) (p : Piece), pieceOf args nodes[k] = some p →
    ∀ σ, S.holds k σ ↔ p.model (inp k σ) (σ (m + k))

/-- The premise left: every component instance with no linked model is `PieceSafe`. -/
def RestSafe {m : Nat} {nodes : List Node} (args : List (String × List Nat)) (S : Sem Bundle m nodes) : Prop :=
  ∀ k (hk : k < nodes.length), nodes[k].kind ≠ "<==" → pieceOf args nodes[k] = none →
    PieceSafe (S.holds k) nodes[k].reads (m + k)

theorem templates_safe_of_link (hf : Fermat) {m : Nat} {nodes : List Node} {args : List (String × List Nat)}
    (S : Sem Bundle m nodes) (L : Link args S) (hR : RestSafe args S) : TemplatesSafe S := by
  intro k hk hl
  cases hp : pieceOf args nodes[k] with
  | none => exact hR k hk hl hp
  | some p =>
    have hok : p.ok := by
      unfold pieceOf at hp
      split at hp
      · exact Piece.ofNode_ok hp
      · cases hp
    intro σ τ hs ht hr
    rw [L.holds_model k hk p hp] at hs ht
    exact piece_safe hf hok _ _ (L.inp k) (L.inp_reads k hk) σ τ hs ht hr

/-- The kinds of the component instances `RestSafe` still covers, in cut order. -/
def restKinds (args : List (String × List Nat)) (nodes : List Node) : List String :=
  (nodes.filter fun n => n.kind != "<==" && (pieceOf args n).isNone).map (·.kind)

def linkedCount (args : List (String × List Nat)) (nodes : List Node) : Nat :=
  (nodes.filter fun n => (pieceOf args n).isSome).length

namespace LoanAction
open Proofs.GlueGen.LoanAction Proofs.GlueInstances.LoanAction

/-- 34 instances linked: `Num2Bits` 2, `LessThan` 5, `LessEqThan` 7, `IsZero` 4, `IsEqual` 11, `ForceEqualIfEnabled` 3,
`DivRem` 2. The `is[i]` `IsEqual` array (`loan_action.circom:219`) has no scalar arguments and stays in `RestSafe`. -/
theorem linked : linkedCount args nodes = 34 ∧
    restKinds args nodes =
      ["IsEqual", "Range", "Range", "Range", "Range", "Range", "Range", "Range", "Range", "Range", "Range", "Range",
       "Range", "Bps10k", "Bps10k", "Bps10k", "Bps10k", "Bps10k", "Bps10k", "StateCfg", "StateRound", "StateCover",
       "StateLeaf", "MerkleProof", "MerkleProof", "Poseidon", "NotePk", "CollLockNote", "TermsOuter", "TermsRest",
       "Poseidon", "Interest", "Range", "Poseidon", "Poseidon", "TermsRest", "TermsOuter", "LockV4", "Poseidon",
       "Poseidon", "MerkleProof", "FeeFlat", "EcdhBlind", "EcdhBlind", "Poseidon", "Poseidon", "Poseidon", "Poseidon",
       "Poseidon", "ValueAt", "ValueAt", "OverLine", "OverLine", "DeadlineEarly", "RateSumLe", "CollFor", "Min184",
       "OutBlind", "OutBlind", "Note", "Note", "Note", "JoinSplit2", "DummyNull", "Note", "PadLeaf", "Note",
       "PadLeaf", "Note", "PadLeaf", "Poseidon", "Poseidon", "Range", "StateRound", "StateCover", "StateLeaf",
       "EcdhBlind", "PoseidonEx", "Poseidon", "Poseidon", "Poseidon", "PoseidonEx", "Poseidon", "Poseidon",
       "Poseidon", "Poseidon", "Poseidon", "SpentGap"] := by
  decide +kernel

/-- **loan_action_det_fp**: `loan_action_det` with `TemplatesSafe` reduced to `RestSafe`. -/
theorem loan_action_det_fp (hf : Fermat) (S : Sem Bundle m nodes) (L : Link args S) (hR : RestSafe args S)
    (σ τ : Nat → Bundle) (hσ : ∀ k, k < nodes.length → S.holds k σ) (hτ : ∀ k, k < nodes.length → S.holds k τ)
    (hin : ∀ w, w < m → σ w = τ w) : ∀ o ∈ outputs, ∀ w, wireOf m nodes o = some w → σ w = τ w :=
  loan_action_det S (templates_safe_of_link hf S L hR) σ τ hσ hτ hin

/-- `loan_action_det_fp` with `Fermat` discharged (`GluePrime.fermat_bn254`): only `RestSafe` and `Link` remain. -/
theorem loan_action_det_closed (S : Sem Bundle m nodes) (L : Link args S) (hR : RestSafe args S)
    (σ τ : Nat → Bundle) (hσ : ∀ k, k < nodes.length → S.holds k σ) (hτ : ∀ k, k < nodes.length → S.holds k τ)
    (hin : ∀ w, w < m → σ w = τ w) : ∀ o ∈ outputs, ∀ w, wireOf m nodes o = some w → σ w = τ w :=
  loan_action_det_fp Proofs.GluePrime.fermat_bn254 S L hR σ τ hσ hτ hin

end LoanAction

namespace Js4c
open Proofs.GlueGen.Js4c Proofs.GlueInstances.Js4c

/-- 2 instances linked: the `IsEqual`s `agentM`, `ownerM` (`js4c.circom:106-110`). -/
theorem linked : linkedCount args nodes = 2 ∧
    restKinds args nodes =
      ["Bool", "NotePk", "CapId", "CapState", "CapNul", "JoinSplitC", "Bool", "FeeLane", "Note", "Note", "Note",
       "Range", "CapParams", "CapStep", "Range", "Range", "Poseidon", "CapState", "CapCt", "Poseidon", "Poseidon"] := by
  decide +kernel

theorem js4c_det_fp (hf : Fermat) (S : Sem Bundle m nodes) (L : Link args S) (hR : RestSafe args S)
    (σ τ : Nat → Bundle) (hσ : ∀ k, k < nodes.length → S.holds k σ) (hτ : ∀ k, k < nodes.length → S.holds k τ)
    (hin : ∀ w, w < m → σ w = τ w) : ∀ o ∈ outputs, ∀ w, wireOf m nodes o = some w → σ w = τ w :=
  js4c_det S (templates_safe_of_link hf S L hR) σ τ hσ hτ hin

/-- `js4c_det_fp` with `Fermat` discharged (`GluePrime.fermat_bn254`): only `RestSafe` and `Link` remain. -/
theorem js4c_det_closed (S : Sem Bundle m nodes) (L : Link args S) (hR : RestSafe args S)
    (σ τ : Nat → Bundle) (hσ : ∀ k, k < nodes.length → S.holds k σ) (hτ : ∀ k, k < nodes.length → S.holds k τ)
    (hin : ∀ w, w < m → σ w = τ w) : ∀ o ∈ outputs, ∀ w, wireOf m nodes o = some w → σ w = τ w :=
  js4c_det_fp Proofs.GluePrime.fermat_bn254 S L hR σ τ hσ hτ hin

end Js4c

namespace FeeLane
open Proofs.GlueGen.FeeLane Proofs.GlueInstances.FeeLane

/-- 19 instances linked: `Num2Bits` 11, `LessThan` 4, `LessEqThan` 2, `IsZero` 1, `DivRem` 1. -/
theorem linked : linkedCount args nodes = 19 ∧
    restKinds args nodes =
      ["EcdhBlind", "Poseidon", "Poseidon", "Poseidon", "Poseidon"] := by
  decide +kernel

theorem fee_lane_unique_fp (hf : Fermat) (S : Sem Bundle m nodes) (L : Link args S) (hR : RestSafe args S)
    (σ τ : Nat → Bundle) (hσ : ∀ k, k < nodes.length → S.holds k σ) (hτ : ∀ k, k < nodes.length → S.holds k τ)
    (hin : ∀ w, w < m → σ w = τ w) : ∀ o ∈ outputs, ∀ w, wireOf m nodes o = some w → σ w = τ w :=
  fee_lane_unique S (templates_safe_of_link hf S L hR) σ τ hσ hτ hin

/-- `fee_lane_unique_fp` with `Fermat` discharged (`GluePrime.fermat_bn254`): only `RestSafe` and `Link` remain. -/
theorem fee_lane_unique_closed (S : Sem Bundle m nodes) (L : Link args S) (hR : RestSafe args S)
    (σ τ : Nat → Bundle) (hσ : ∀ k, k < nodes.length → S.holds k σ) (hτ : ∀ k, k < nodes.length → S.holds k τ)
    (hin : ∀ w, w < m → σ w = τ w) : ∀ o ∈ outputs, ∀ w, wireOf m nodes o = some w → σ w = τ w :=
  fee_lane_unique_fp Proofs.GluePrime.fermat_bn254 S L hR σ τ hσ hτ hin

end FeeLane

end Proofs.GlueLink
