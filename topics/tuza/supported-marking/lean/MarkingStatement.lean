import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A supported cover in a four-clique-free graph

Independent statement. The vertices of a triangle form an unordered finite
set. Its three edges are the unordered pairs of different vertices in it.
Both parameters in the saving refer to the given maximum packing.
-/
noncomputable section
namespace TuzaMarking
open scoped Classical
universe u

variable {V : Type u}

/-- All unordered pairs of different vertices of a set. -/
def sides (T : Finset V) : Finset (Sym2 V) :=
  T.sym2.filter (fun e => ¬e.IsDiag)

/-- Edges of the packed triangles. -/
def support (P : Finset (Finset V)) : Finset (Sym2 V) :=
  P.biUnion sides

/-- Distinct triangles have no common edge. -/
def Packing (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, G.IsNClique 3 T) ∧
  (∀ T ∈ P, ∀ U ∈ P, ∀ e ∈ sides T, e ∈ sides U → T = U)

/-- The triangle U meets the entire packing in exactly one edge, on T. -/
def Page (G : SimpleGraph V) (P : Finset (Finset V)) (T U : Finset V) : Prop :=
  G.IsNClique 3 U ∧ ∃ e ∈ sides T, sides U ∩ support P = {e}

def Active (G : SimpleGraph V) (P : Finset (Finset V)) (T : Finset V) : Prop :=
  ∃ U, Page G P T U

def Multiple (G : SimpleGraph V) (P : Finset (Finset V)) (T : Finset V) : Prop :=
  ∃ U W, Page G P T U ∧ Page G P T W ∧ U ≠ W

/-- The additive form of the bound avoids truncated subtraction. -/
def Intended : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (P : Finset (Finset V)),
    G.CliqueFree 4 → Packing G P → (∀ Q, Packing G Q → Q.card ≤ P.card) →
    ∃ C : Finset (Sym2 V), C ⊆ support P ∧
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
        s(a,b) ∈ C ∨ s(a,c) ∈ C ∨ s(b,c) ∈ C) ∧
      C.card + (P.filter (Active G P)).card + (P.filter (Multiple G P)).card ≤ 3 * P.card

end TuzaMarking
