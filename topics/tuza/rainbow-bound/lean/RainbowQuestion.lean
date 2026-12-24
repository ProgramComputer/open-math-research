import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-! TUZA-10, Exact colored-support formulation, R.
Any finite graph and its finite palette of used colors may be relabeled by
natural numbers. Encode each undirected edge once, smaller endpoint first. -/
namespace Rainbow
open Finset

abbrev Edge := ℕ × ℕ × ℕ
abbrev lo (e : Edge) := e.1
abbrev hi (e : Edge) := e.2.1
abbrev color (e : Edge) := e.2.2
abbrev touches (e : Edge) (v : ℕ) := lo e = v ∨ hi e = v
abbrev separate (e f : Edge) :=
  lo e ≠ lo f ∧ lo e ≠ hi f ∧ hi e ≠ lo f ∧ hi e ≠ hi f

def Simple (V : Finset ℕ) (E : Finset Edge) : Prop :=
  (∀ e ∈ E, lo e ∈ V ∧ hi e ∈ V ∧ lo e < hi e) ∧
  ∀ e ∈ E, ∀ f ∈ E, lo e = lo f → hi e = hi f → e = f

/-- If the vertices in a triangle are i < j < k, its edges include
e = ij, f = jk and g = ik, in this order. -/
def TriangleFree (E : Finset Edge) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, hi e = lo f →
    ∀ g ∈ E, lo g = lo e → hi g ≠ hi f

def Proper (E : Finset Edge) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → color e = color f → separate e f

def Feasible (V : Finset ℕ) (E : Finset Edge) (x : Edge → ℝ) : Prop :=
  (∀ e ∈ E, 0 ≤ x e) ∧
  (∀ v ∈ V, ∑ e ∈ E.filter (fun e => touches e v), x e = 1) ∧
  ∀ c ∈ E.image color, ∑ e ∈ E.filter (fun e => color e = c), x e ≤ 1

def IsVertexCover (V : Finset ℕ) (E : Finset Edge) (C : Finset ℕ) : Prop :=
  C ⊆ V ∧ ∀ e ∈ E, lo e ∈ C ∨ hi e ∈ C

def IsRainbowMatching (E M : Finset Edge) : Prop :=
  M ⊆ E ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → separate e f ∧ color e ≠ color f

/-- On a finite graph the comparison of the minimum and maximum is
equivalent to the existence of witnesses satisfying the same inequality. -/
def R : Prop :=
  ∀ (V : Finset ℕ) (E : Finset Edge) (x : Edge → ℝ),
    Simple V E → TriangleFree E → Proper E → Feasible V E x →
    ∃ (C : Finset ℕ) (M : Finset Edge),
      IsVertexCover V E C ∧ IsRainbowMatching E M ∧ C.card ≤ 2 * M.card

def Disproof : Prop := ¬ R
end Rainbow
