/-! ARG-GLUE-2's composition lemma (formal/circuits/GLUE.md §2, facts G1-G4) over an explicit cut.

A circuit is cut into `m` main inputs (wires `0 … m-1`) and a list of nodes; node `k` drives wire `m + k`. A node is a
component instance (its template's constraints) or a main-level `<==` signal. For every input port its template
declares, a node lists the wires its wiring reads. `CutOk` is the cut-boundary check: every declared port is wired and
reads only main inputs or earlier nodes (G2's witness order). `PieceSafe` is the piece contract (Picus Det): two
assignments that satisfy the piece and agree on what it reads agree on its output. -/
namespace Proofs.GluePiece

structure Node where
  name : String
  kind : String
  line : Nat
  declared : List String
  ports : List (String × List Nat)

def Node.reads (n : Node) : List Nat := n.ports.flatMap (·.2)

def Node.cutOk (n : Node) (avail : Nat) : Bool :=
  n.declared.all (fun p => n.ports.any (·.1 == p)) && n.reads.all (· < avail)

def cutFrom : Nat → List Node → Bool
  | _, [] => true
  | a, n :: ns => n.cutOk a && cutFrom (a + 1) ns

def CutOk (m : Nat) (nodes : List Node) : Bool := cutFrom m nodes

def PieceSafe {V : Type} (holds : (Nat → V) → Prop) (reads : List Nat) (out : Nat) : Prop :=
  ∀ σ τ : Nat → V, holds σ → holds τ → (∀ w ∈ reads, σ w = τ w) → σ out = τ out

theorem cutFrom_get : ∀ (ns : List Node) (a k : Nat) (hk : k < ns.length), cutFrom a ns = true →
    ns[k].cutOk (a + k) = true
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n :: ns, a, k, hk, h => by
    simp only [cutFrom, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := cutFrom_get ns (a + 1) k (by simpa using hk) h.2
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

theorem reads_lt {n : Node} {a : Nat} (h : n.cutOk a = true) : ∀ w ∈ n.reads, w < a := by
  simp only [Node.cutOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- **compose_piece_safe** (GLUE.md §2). If the cut is well formed and every node is `PieceSafe`, any two assignments
that satisfy every node and agree on the main inputs agree on every wire of the cut. Extra `===` checks only remove
assignments (G4): they are any further hypothesis on `σ`, `τ`. -/
theorem compose_piece_safe {V : Type} (m : Nat) (nodes : List Node) (sem : Nat → (Nat → V) → Prop)
    (hcut : CutOk m nodes = true)
    (hsafe : ∀ k (hk : k < nodes.length), PieceSafe (sem k) nodes[k].reads (m + k))
    (σ τ : Nat → V) (hσ : ∀ k, k < nodes.length → sem k σ) (hτ : ∀ k, k < nodes.length → sem k τ)
    (hin : ∀ w, w < m → σ w = τ w) : ∀ w, w < m + nodes.length → σ w = τ w := by
  intro w
  induction w using Nat.strongRecOn with
  | _ w ih =>
    intro hw
    by_cases hm : w < m
    · exact hin w hm
    · have hk : w - m < nodes.length := by omega
      have hwk : w = m + (w - m) := by omega
      rw [hwk]
      apply hsafe (w - m) hk σ τ (hσ _ hk) (hτ _ hk)
      intro r hr
      have := reads_lt (cutFrom_get nodes m (w - m) hk hcut) r hr
      exact ih r (by omega) (by omega)

/-- A main-level `x <== e` is `PieceSafe`: `e` reads only its wires. -/
theorem let_safe {V : Type} (reads : List Nat) (out : Nat) (f : (Nat → V) → V)
    (hf : ∀ σ τ : Nat → V, (∀ w ∈ reads, σ w = τ w) → f σ = f τ) :
    PieceSafe (fun σ => σ out = f σ) reads out :=
  fun σ τ hσ hτ h => by rw [hσ, hτ, hf σ τ h]

end Proofs.GluePiece
