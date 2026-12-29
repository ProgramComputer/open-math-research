import Mathlib.Basic.Real.Basic

noncomputable section

namespace Congestion

/-- Total cost difference on one monomial resource when all opponents use O.
The load at D is X, the load at O is Y, and Z players use it in both actions. -/
def «first» (X Y Z j : ℕ) : ℝ :=
  ((X : ℝ) - Z) * ((Y : ℝ) + 1) ^ j - ((Y : ℝ) - Z) * (Y : ℝ) ^ j

/-- Total cost difference on the resource when all opponents use D. -/
def lastDiff (X Y Z j : ℕ) : ℝ :=
  ((X : ℝ) - Z) * (X : ℝ) ^ j - ((Y : ℝ) - Z) * ((X : ℝ) + 1) ^ j

/-- Quadratic coefficient of the total cost difference as a function of the
common probability of independently playing D. Only powers up to two are used. -/
def curve (X Y Z j : ℕ) : ℝ :=
  if j = 2 then
    ((X : ℝ) - Y) * (((X : ℝ) - Y) ^ 2 - 3 * (((X : ℝ) - Z) + ((Y : ℝ) - Z)) + 2)
  else 0

end Congestion

end
