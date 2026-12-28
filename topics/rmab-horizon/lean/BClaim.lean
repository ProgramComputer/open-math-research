import BQuestion

/-!
Narasimha and Gast, arXiv:2511.08097v2, §4.1, Conjecture 1.
Take N = 2 M², tolerance 1/8 and zero balance multiplier. Allow any
constant c ≥ 0, in particular sqrt(π/2). The last two strict inequalities
contradict (15) with a uniform horizon and (21) with B/ε = 160.
-/
noncomputable section
namespace Bandit

def Counterexample : Prop :=
  ∀ (τ : ℕ) (c : ℝ), 0 ≤ c → ∃ (M : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
    Valid δ ∧ Mixing δ ∧ LP δ (2*M^2) ∧
    ∀ π : Schedule, (∀ i, feasible (2*M^2) (π i)) →
      ∀ s : Config, s.length = 2*M^2 →
      (∃ C : ℝ, ∀ t : ℕ, total δ π t 0 s ≤ 9/16 * t * s.length + C) ∧
      ∀ g, Gain δ π s g → g ≤ 9/16 ∧
        g < 1 - 1/8 - τ/2 * 21 * c/M ∧ g < 1 - 1/8 - 160 * 21 * c/M

end Bandit
