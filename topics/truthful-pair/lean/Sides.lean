import FacilitySites
import Mathlib.Data.Fintype.Sum

/-! Two opposing singleton approval groups. Fixing all reports on
one side gives a one-site strategyproof rule for the other side. -/
noncomputable section
namespace TwoFacility.Lower
open Finset
abbrev C := Fin 4
abbrev O := Outcome C
abbrev Voters (a b : ℕ) := Fin a ⊕ Fin b
abbrev Rule (a b : ℕ) (X : Type) := (Voters a b → X) → O
variable {X : Type} {a b : ℕ}

structure Geometry (X : Type) where
  d : X → X → ℝ
  leaf : C → X
  nd : ∀ x y, 0 ≤ d x y
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  inj : Function.Injective leaf

namespace Geometry
variable (L : Geometry X)

def game (a b : ℕ) : Game (Voters a b) C X where
  A := (univ : Finset (Fin a)).disjSum ∅
  B := (∅ : Finset (Fin a)).disjSum univ
  D := ∅
  dist := L.d
  site := L.leaf
  nd := L.nd
  zero := L.zero
  symm := L.symm
  tri := L.tri
  inj := L.inj
  ab := by
    apply Finset.disjoint_left.mpr
    intro i
    cases i <;> simp
  ad := disjoint_empty_right _
  bd := disjoint_empty_right _
  two := ⟨0, 1, by decide⟩

theorem pop : (L.game a b).pop = a + b := by
  simp [Game.pop,game]

theorem all (i : Voters a b) :
    i ∈ (L.game a b).A ∨ i ∈ (L.game a b).B ∨ i ∈ (L.game a b).D := by
  cases i <;> simp [game]

def bill {n : ℕ} (u : Fin n → X) (k : C) : ℝ := ∑ i, L.d (u i) (L.leaf k)

theorem split (u : Fin a → X) (v : Fin b → X) (o : O) :
    (L.game a b).social (Sum.elim u v) o = L.bill u o.val.1 + L.bill v o.val.2 := by
  simp [Game.social,game,bill]

theorem constant_bill (n : ℕ) (x : X) (k : C) :
    L.bill (fun _ : Fin n => x) k = n * L.d x (L.leaf k) := by
  simp [bill]

theorem bill_nn (u : Fin a → X) (k : C) : 0 ≤ L.bill u k :=
  sum_nonneg (fun _ _ => L.nd _ _)

theorem bill_zero (ha : 0 < a) (t k : C)
    (h : L.bill (fun _ : Fin a => L.leaf t) k ≤ 0) : k = t := by
  rw [constant_bill] at h
  apply Eq.symm
  apply L.inj
  apply (L.zero _ _).mp
  exact le_antisymm (nonpos_of_mul_nonpos_right h (Nat.cast_pos.mpr ha)) (L.nd _ _)

def honest (f : (Fin a → X) → C) : Prop :=
  ∀ (u v : Fin a → X) (i : Fin a), (∀ j, j ≠ i → u j = v j) →
    L.d (u i) (L.leaf (f u)) ≤ L.d (u i) (L.leaf (f v))

theorem left_rule (m : Rule a b X) (hm : (L.game a b).SP m) (v : Fin b → X) :
    L.honest (fun u => (m (Sum.elim u v)).val.1) := by
  intro x y i h
  have he : ∀ j, j ≠ Sum.inl i → Sum.elim x v j = Sum.elim y v j := by
    rintro (j|j) hj
    · exact h j (fun e => hj (congrArg Sum.inl e))
    · rfl
  simpa [Game.cost,game] using hm _ _ _ he

theorem right_rule (m : Rule a b X) (hm : (L.game a b).SP m) (u : Fin a → X) :
    L.honest (fun v => (m (Sum.elim u v)).val.2) := by
  intro x y i h
  have he : ∀ j, j ≠ Sum.inr i → Sum.elim u x j = Sum.elim u y j := by
    rintro (j|j) hj
    · rfl
    · exact h j (fun e => hj (congrArg Sum.inr e))
  simpa [Game.cost,game] using hm _ _ _ he

end Geometry
end TwoFacility.Lower
end
