import CycleNumeratorVariation
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.CycleProbability
open Finset
open private reciprocal_width_lt from CycleNumeratorVariation

/-- The first regular bin includes the positive terminal jump at degree 2k. -/
theorem first_regular_bin_mass {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 2 ≤ k) :
    (k:ℝ)*(∑ s ∈ Ico (k+1) (2*k+1), |numeratorDiff k d s|) ≤ 1/2+1/(k:ℝ) := by
  rw [sum_Ico_succ_top (by omega : k+1 ≤ 2*k),hd.first_block_variation (by omega),mul_add]
  have pos : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have first := mul_le_mul_of_nonneg_left (reciprocal_width_lt (by omega : 0<k)).le pos.le
  have last := hd.numeratorDiff_at_twice_pos_lt hk
  rw [abs_of_pos last.1]
  have second := mul_le_mul_of_nonneg_left last.2.le pos.le
  have a : (k:ℝ)*(1/(2*(k:ℝ))) = 1/2 := by field_simp
  have b : (k:ℝ)*(1/(4*(k:ℝ)^2)) ≤ 1/(k:ℝ) := by
    field_simp
    nlinarith only [sq_nonneg (k:ℝ)]
  rw [a] at first
  exact add_le_add first (second.trans b)

#print axioms first_regular_bin_mass
end OpenMathResearch.LongCycleExcedances.CycleProbability
