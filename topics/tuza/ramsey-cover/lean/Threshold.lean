import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace TriangleThreshold
open Finset

noncomputable section
universe u v
/-- An edge copy e of the finite graph joins left e and right e. -/
structure Graph (V : Type v) (E : Type u) where
  edges : Finset E
  left : E → V
  right : E → V
  different : ∀ e ∈ edges, left e ≠ right e

variable {V : Type v} {E : Type u}

def Pair (G : Graph V E) (e : E) (a b : V) : Prop :=
  (G.left e = a ∧ G.right e = b) ∨ (G.left e = b ∧ G.right e = a)

def Triangle (G : Graph V E) (e f g : E) : Prop :=
  ∃ a b c, Pair G e a b ∧ Pair G f b c ∧ Pair G g c a

def Covers (G : Graph V E) (C : Finset E) : Prop :=
  ∀ e ∈ G.edges, ∀ f ∈ G.edges, ∀ g ∈ G.edges, Triangle G e f g →
    e ∈ C ∨ f ∈ C ∨ g ∈ C

def Lower (G : Graph V E) (t : ℕ) : Prop :=
  ∀ C : Finset E, C ⊆ G.edges → Covers G C → t ≤ C.card

def Weight (G : Graph V E) (w : E → ℕ) (N : ℕ) : Prop :=
  ∀ e ∈ G.edges, ∀ f ∈ G.edges, ∀ g ∈ G.edges, Triangle G e f g →
    12 * N ≤ w e + w f + w g

def TriangleFreeOn (Q : Finset E) (A : E → E → Prop) : Prop :=
  (∀ e ∈ Q, ¬ A e e) ∧ (∀ e ∈ Q, ∀ f ∈ Q, A e f → A f e) ∧
  (∀ e ∈ Q, ∀ f ∈ Q, ∀ g ∈ Q, A e f → A f g → ¬ A g e)

def IndependentOn (I : Finset E) (A : E → E → Prop) : Prop :=
  ∀ e ∈ I, ∀ f ∈ I, ¬ A e f

def Result (G : Graph V E) (t N : ℕ) (w : E → ℕ) : Prop :=
  ∃ Q : Finset E, Q ⊆ G.edges ∧ t ≤ 2 * Q.card ∧
    ∃ A : E → E → Prop, TriangleFreeOn Q A ∧
      ∀ I : Finset E, I ⊆ Q → IndependentOn I A →
        12 * N * t + 3 * N * I.card ≤ 2 * ∑ e ∈ G.edges, w e

def above (S : Finset E) (w : E → ℕ) (i : ℕ) : Finset E := S.filter (fun e => i < w e)

end
end TriangleThreshold
