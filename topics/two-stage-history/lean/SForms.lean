import KBase

noncomputable section
namespace Threshold
open Finset

/-- Squared norm for the Laguerre basis of parameter one. -/
def sizeForm (m : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, (i + 1 : ℝ) * (c i)^2

/-- The first moment of a square when the next coefficient c m is zero. -/
def stepForm (m : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, (i + 1 : ℝ) * (i + 2 : ℝ) * (c i - c (i+1))^2

end Threshold
