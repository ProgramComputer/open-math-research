import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-! The two proposed lists in the 37-site, six-draw problem.
The probability has a common positive denominator, so count winning subsets. -/

open Finset
noncomputable section
namespace Alloc

def d : ℝ := 11 / 64
def valid (x : ℕ → ℝ) : Prop :=
  (∀ i ∈ range 37, 0 ≤ x i) ∧ ∑ i ∈ range 37, x i = 1

def wins (x : ℕ → ℝ) : ℕ :=
  (((range 37).powersetCard 6).filter fun T => d < ∑ i ∈ T, x i).card

def optimal (x : ℕ → ℝ) : Prop :=
  valid x ∧ ∀ y, valid y → wins y ≤ wins x

def equal (s : ℕ) (i : ℕ) : ℝ := if i < s then 1 / (s : ℝ) else 0

/-- Strict floor with step 1 or 2. The residue is imposed separately. -/
def below (s : ℕ) (x step : ℝ) : Prop := s < x ∧ x ≤ s + step

def published (s : ℕ) : Prop :=
  below s (1/d) 1 ∨ (s%2 = 1 ∧ below s (1/(2*d-1)) 2) ∨
  s ∈ [5, 7, 8, 11, 14, 17, 20, 23, 26] ∨
  below s (6/d) 1 ∨ (s%2 = 37%2 ∧ below s ((2*6-37)/(2*d-1)) 2) ∨
  s ∈ [37-10, 37-7, 37-6, 37-5, 37-4, 37-3, 37]

def earlier (s : ℕ) : Prop :=
  published s ∨ s ∈ [37-24, 37-21, 37-18, 37-15, 37-13, 37-12, 37-9]

def Claim : Prop :=
  0 < d ∧ d < 1 ∧
    ¬ ∃ s : ℕ, 1 ≤ s ∧ s ≤ 37 ∧ (published s ∨ earlier s) ∧ optimal (equal s)

end Alloc
end
