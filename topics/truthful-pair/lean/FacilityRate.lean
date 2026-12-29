import Mathlib.Basic.Real.Basic

noncomputable section
namespace TwoFacility
def high (n : ℕ) : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
def low (n : ℕ) : ℝ := ((n / 2 : ℕ) : ℝ)

def halfFactor (n : ℕ) : ℝ :=
  1 + (high n * low n - n) / (high n ^ 2 + low n ^ 2)

def factor (n : ℕ) : ℝ := 1 + 2 * halfFactor n

end TwoFacility
