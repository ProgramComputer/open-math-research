import IntermediatePoleRectangle
import IntermediatePoleHeights

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

/-- One height rectangle supplies the absolute odd-pole envelope at every
degree j ≥ 2, with precisely the sixteen retained modes and tail of the checker. -/
theorem intermediate_numerator_lattice_box {s v c : ℝ} (hs : 0 ≤ s) (hsv : s ≤ v)
    (hc : 0 < c) (hcπ : c ≤ π) {j : ℕ} (hj : 2 ≤ j)
    (rho : ℕ → ℝ) (major : ∀ (i : ℕ), i < 16 →
      sqrt ((v^2+c^2)/(v^2 + ((2*(i:ℝ)+1)*c)^2)) ≤ rho i) :
    ‖numeratorLogSeries s j‖ ≤ 2/(j:ℝ)*
      ((∑ i ∈ range 16, rho i^j) + ((1+v^2/c^2)/62)*rho 15^(j-2)) := by
  have cap (i : ℕ) (hi : i<16) := (normalizedOddRadius_box hs hsv hc hcπ i).trans (major i hi)
  have nonnegative : 0 ≤ rho 15 := (sqrt_nonneg _).trans (major 15 (by decide))
  have scale := normalizedOddRadius_tail_scale hs hsv hc hcπ
  apply (numerator_log_lattice_rectangle s hj rho cap).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right scale (by norm_num))
    (pow_nonneg nonnegative _)

#print axioms intermediate_numerator_lattice_box
end OpenMathResearch.LongCycleExcedances
