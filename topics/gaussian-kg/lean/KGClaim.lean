import Mathlib.Probability.Distributions.Gaussian.Real

/-! Edwards, Fearnhead and Glazebrook, arXiv:1607.05970v2, §6.
All values use x = current mean minus activation charge. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section
namespace Bonus

/-- The observation minus the current mean is the sum of the centered latent mean
and independent observation noise. Divide by n + 1 to update the posterior mean. -/
def shock (n : ℕ) : Measure ℝ :=
  ((gaussianReal 0 (n : ℝ≥0)⁻¹) ∗ (gaussianReal 0 1)).map
    (fun y => ((n : ℝ) + 1)⁻¹ * y)

/-- Unrestricted stopping problem (4.7) with t stages left. -/
def V (g : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | t+1, n, x => max (x + g * ∫ z, V g t (n+1) (x+z) ∂shock n) 0

/-- The second decision binds for the remaining t stages, equation (4.9). -/
def W (g : ℝ) (t n : ℕ) (x : ℝ) : ℝ :=
  max (x + g * ((1-g^t)/(1-g)) * ∫ z, max (x+z) 0 ∂shock n) 0

/-- Equations (4.8) and (4.10) at prior mean zero. The horizon is t+1.
At mean μ the minimum charge is translated by μ since x = μ - charge. -/
def IsBonus (F : ℕ → ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ t, IsLeast {l : ℝ | F t (-l) = 0} (a t)) ∧
    Tendsto a atTop (𝓝 b)

/-- A violation of Conjecture 18 for precisions 1 and 2. For initial means 0 and m,
arm one is strictly preferred by KGI even though GI and the greedy rule prefer two.
On an event of positive probability its GI rises but KGI switches to arm two. -/
def Claim : Prop :=
  ∃ g G₁ G₂ K₁ K₂ m : ℝ, 0 < g ∧ g < 1 ∧
    IsBonus (fun t => V g (t+1) 1) G₁ ∧ IsBonus (fun t => V g (t+1) 2) G₂ ∧
    IsBonus (fun t => W g t 1) K₁ ∧ IsBonus (fun t => W g t 2) K₂ ∧
    0 < m ∧ G₁ - G₂ < m ∧ m < K₁ - K₂ ∧
    0 < shock 1 {z | G₁ < z + G₂ ∧ z + K₂ < m + K₂}

end Bonus
