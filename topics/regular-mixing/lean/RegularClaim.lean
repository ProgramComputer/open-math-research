import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Regular optimal mixing with two states and two rules. The discrepancy
is Definition 27, (26), of van der Laan, TI 2010-036/4, p. 28. -/
noncomputable section
namespace Mixing
open Finset

abbrev Policy := ℕ → Bool

def count (w : Policy) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => count w i k + if w (i+k) then 1 else 0

def Regular (w : Policy) : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
    ∀ i k : ℕ, |(count w i k : ℝ) - (k : ℝ)*θ| < 1

def mech (t : ℝ) : Policy :=
  fun i => decide (⌊(i : ℝ)*t⌋₊ < ⌊((i : ℝ)+1)*t⌋₊)

def Mechanical (w : Policy) : Prop := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ w = mech t

/-- Each rule has two transition probabilities to the first state
and two state-dependent rewards. The other probabilities are complements. -/
structure Rule where
  first : ℝ
  second : ℝ
  r₁ : ℝ
  r₂ : ℝ

def Rule.good (d : Rule) : Prop :=
  0 ≤ d.first ∧ d.first ≤ 1 ∧ 0 ≤ d.second ∧ d.second ≤ 1 ∧
  |d.first - d.second| < 1

def Rule.act (d : Rule) (p : ℝ) := p*d.first + (1-p)*d.second
def Rule.pay (d : Rule) (p : ℝ) := p*d.r₁ + (1-p)*d.r₂

abbrev System := Bool → Rule

def law (D : System) (w : Policy) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | n+1 => (D (w n)).act (law D w p n)

def total (D : System) (w : Policy) (p : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (D (w i)).pay (law D w p i)

/-- A common regular word attains the gain for every initial law.
The upper bound is uniform even if the action word varies with the horizon. -/
def Claim : Prop :=
  ∀ D : System, (∀ r, (D r).good) →
    ∃ (w : Policy) (g : ℝ), Regular w ∧ Mechanical w ∧
      ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ n : ℕ,
        (n : ℝ)*(g-ε) - B ≤ total D w p n ∧
        ∀ v : Policy, total D v p n ≤ (n : ℝ)*(g+ε) + B

end Mixing
end
