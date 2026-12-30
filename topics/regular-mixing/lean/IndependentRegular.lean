import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Independent formulation of the regular open-loop schedule question.
In both the state space and the action alphabet, true is 1 and false is 2.
The three arguments of P are the action, old state and new state.
-/
namespace IndependentRegular

noncomputable section

abbrev Kernel := Bool → Bool → Bool → ℝ
abbrev Rewards := Bool → Bool → ℝ
abbrev Schedule := ℕ → Bool

def Stochastic (P : Kernel) : Prop :=
  (∀ a i j, 0 ≤ P a i j) ∧ (∀ a i, P a i true + P a i false = 1)

def Contracting (P : Kernel) : Prop :=
  ∀ a, |P a true true - P a false true| < 1

/-- Probability of state 1 before action number n, starting at time zero. -/
def law (P : Kernel) (w : Schedule) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | n + 1 =>
    let q := law P w p n
    q * P (w n) true true + (1 - q) * P (w n) false true

def total (P : Kernel) (r : Rewards) (w : Schedule) (p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (law P w p k * r (w k) true + (1 - law P w p k) * r (w k) false)

def ZeroPhase (w : Schedule) (θ : ℝ) : Prop :=
  ∀ k : ℕ, (if w k then (1 : ℤ) else 0) =
    ⌊((k : ℝ) + 1) * θ⌋ - ⌊(k : ℝ) * θ⌋

def Regular (w : Schedule) (θ : ℝ) : Prop :=
  ∀ i m : ℕ,
    |(∑ k ∈ Finset.range m, if w (i + k) then (1 : ℝ) else 0) - (m : ℝ) * θ| < 1

/-- The same schedule and gain work for every initial law. The same
    error allowance works for all horizons and all competing schedules. -/
def Claim : Prop :=
  ∀ (P : Kernel) (r : Rewards), Stochastic P → Contracting P →
    ∃ (w : Schedule) (θ g : ℝ),
      0 ≤ θ ∧ θ ≤ 1 ∧ ZeroPhase w θ ∧ Regular w θ ∧
      ∀ ε : ℝ, 0 < ε → ∃ B : ℝ,
        ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ n : ℕ,
          (n : ℝ) * (g - ε) - B ≤ total P r w p n ∧
          ∀ v : Schedule, total P r v p n ≤ (n : ℝ) * (g + ε) + B

end
end IndependentRegular
