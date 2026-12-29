import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Strong equilibrium in unweighted Max-3-Cut. See Carosi et al.,
arXiv:1810.09278v1, §§2 and 7, and Gogoi, arXiv:2610.04948, §4. -/
noncomputable section
namespace CutGame
open Finset
open scoped Classical

inductive Color where
  | red | green | blue
  deriving DecidableEq

variable {α : Type}

/-- Each neighbor of a different color contributes one. -/
def payoff (V : Finset α) (edge : α → α → Prop) (p : α → Color) (v : α) : ℕ :=
  ∑ w ∈ V, if edge v w ∧ p w ≠ p v then 1 else 0

/-- All coalition members change color and strictly increase their own payoff.
No vertex outside the coalition changes. -/
def improves (V : Finset α) (edge : α → α → Prop) (p q : α → Color)
    (S : Finset α) : Prop :=
  S.Nonempty ∧ S ⊆ V ∧ (∀ v ∈ V, v ∉ S → q v = p v) ∧
    ∀ v ∈ S, q v ≠ p v ∧ payoff V edge p v < payoff V edge q v

def Claim : Prop :=
  ∃ (α : Type) (V : Finset α) (edge : α → α → Prop),
    V.card = 1255 ∧
    (∃ hub ∈ V, ∀ v ∈ V, edge v hub ∨ ∃ w ∈ V, edge v w ∧ edge w hub) ∧ (∀ v, ¬edge v v) ∧ (∀ v w, edge v w ↔ edge w v) ∧
    ∀ p : α → Color, ∃ (q : α → Color) (S : Finset α), improves V edge p q S

end CutGame
end
