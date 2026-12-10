import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

namespace BoxShift

abbrev Exp (m : ℕ) := Fin m → ℕ

def weight {m : ℕ} (M : Finset (Exp m)) : ℕ := ∑ x ∈ M, ∑ i, x i

def Fits {m : ℕ} (D : ℕ) (M : Finset (Exp m)) (h : Exp m → ℕ) : Prop :=
  ∀ x ∈ M, (∀ i, D * h x ≤ x i) ∧
    ∀ y : Exp m, (∀ i, y i ≤ x i ∧ x i ≤ y i + D * h x) → y ∈ M

def budget {m : ℕ} (M : Finset (Exp m)) (h : Exp m → ℕ) : ℕ := ∑ x ∈ M, h x

def capacity (m D : ℕ) := D * m * (m+1)

def Upper (m D : ℕ) : Prop :=
  ∀ (M : Finset (Exp m)) (h : Exp m → ℕ), Fits D M h →
    capacity m D * budget M h ≤ 2 * weight M

def Sharp (m D : ℕ) : Prop :=
  ∀ a b : ℕ, a * capacity m D < 2*b →
    ∃ (M : Finset (Exp m)) (h : Exp m → ℕ), Fits D M h ∧
      0 < weight M ∧ a * weight M < b * budget M h

end BoxShift
