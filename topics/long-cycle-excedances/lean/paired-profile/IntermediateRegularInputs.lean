import LinearSlabs

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- Transport the angular hypothesis to the slab endpoint for the linear
primitive envelope. The polynomial degrees still belong to the actual row. -/
theorem slab_angle_at_upper_row {n k X : ℕ} (hnX : n ≤ X * k)
    {θ : ℝ} (hU : (6 / 5 : ℝ) ≤ (n : ℝ) * sin θ ^ 2) :
    (6 / 5 : ℝ) ≤ ((X * k : ℕ) : ℝ) * sin θ ^ 2 := by
  have hnR : (n : ℝ) ≤ ((X * k : ℕ) : ℝ) := by exact_mod_cast hnX
  exact hU.trans (mul_le_mul_of_nonneg_right hnR (sq_nonneg _))

#print axioms slab_angle_at_upper_row
end OpenMathResearch.LongCycleExcedances
