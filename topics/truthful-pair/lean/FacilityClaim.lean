import FacilityRate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! Kanellopoulos and Voudouris, arXiv:2610.18006v1, §2 and §5.
Universal strategyproofness means a lottery over deterministic rules fixed
before the private locations are reported. Public data may affect the lottery.
A lower bound on finite metric spaces suffices. There, each deterministic rule
is a finite table, so even arbitrary random seeds give a finite lottery. -/

noncomputable section
namespace TwoFacility

structure Game (I C X : Type) [DecidableEq I] where
  A : Finset I
  B : Finset I
  D : Finset I
  dist : X → X → ℝ
  site : C → X
  nd : ∀ x y, 0 ≤ dist x y
  zero : ∀ x y, dist x y = 0 ↔ x = y
  symm : ∀ x y, dist x y = dist y x
  tri : ∀ x y z, dist x z ≤ dist x y + dist y z
  inj : Function.Injective site
  ab : Disjoint A B
  ad : Disjoint A D
  bd : Disjoint B D
  two : ∃ x y : C, x ≠ y

abbrev Outcome (C : Type) := {p : C × C // p.1 ≠ p.2}

namespace Game
variable {I C X : Type} [DecidableEq I] (G : Game I C X)

def pop : ℕ := G.A.card + G.B.card + G.D.card

def cost (i : I) (x : X) (o : Outcome C) :=
  (if i ∈ G.A ∨ i ∈ G.D then G.dist x (G.site o.val.1) else 0) +
  (if i ∈ G.B ∨ i ∈ G.D then G.dist x (G.site o.val.2) else 0)

def social (x : I → X) (o : Outcome C) :=
  (∑ i ∈ G.A, G.dist (x i) (G.site o.val.1)) +
  (∑ i ∈ G.B, G.dist (x i) (G.site o.val.2)) +
  (∑ i ∈ G.D, G.dist (x i) (G.site o.val.1)) +
  (∑ i ∈ G.D, G.dist (x i) (G.site o.val.2))

def SP (f : (I → X) → Outcome C) : Prop :=
  ∀ (x y : I → X) i, (∀ j, j ≠ i → x j = y j) →
    G.cost i (x i) (f x) ≤ G.cost i (x i) (f y)

/-- A uniform guarantee for all profiles and all distinct comparator sites.
Comparing with every outcome includes the zero-optimum case. -/
def Achieves (r : ℝ) : Prop :=
  ∃ (J : Type) (s : Finset J) (w : J → ℝ) (f : J → (I → X) → Outcome C),
    (∀ j ∈ s, 0 ≤ w j ∧ G.SP (f j)) ∧ (∑ j ∈ s, w j) = 1 ∧
    ∀ (x : I → X) (o : Outcome C),
      (∑ j ∈ s, w j * G.social x (f j x)) ≤ r * G.social x o

end Game

def Claim : Prop := ∀ n : ℕ, 2 ≤ n →
  (∀ (I C X : Type) [DecidableEq I] [Fintype C]
    (G : Game I C X), G.pop = n → (∀ i, i ∈ G.A ∨ i ∈ G.B ∨ i ∈ G.D) →
      G.Achieves (factor n)) ∧
  ∀ r : ℝ, r < factor n →
    ∃ (I C X : Type) (_ : Fintype I) (_ : Fintype C) (_ : Fintype X)
      (di : DecidableEq I) (G : @Game I C X di),
      G.pop = n ∧ (∀ i, i ∈ G.A ∨ i ∈ G.B ∨ i ∈ G.D) ∧ ¬ G.Achieves r

end TwoFacility
end
