import SForms

/-!
# A trial vector for the lower endpoint

The quadratic profile vanishes at the boundary. Its successive differences
are linear. We sum both weighted squares by giving explicit polynomials
whose forward differences are the summands, scaled by 60 to clear denominators.
-/

noncomputable section
namespace Threshold
open Finset

private def lowCoeff (m : ℝ) (i : ℕ) : ℝ := (m - i) * (2 * m - i)

private def lowNormSum (m : ℝ) (i : ℕ) : ℝ :=
  let x : ℝ := i
  x * (x + 1) *
    (120 * m^4 + 240 * m^3 + 130 * m^2 + 12 * m - 2
      - x * (240 * m^3 + 325 * m^2 + 102 * m + 3)
      + x^2 * (195 * m^2 + 162 * m + 23) - x^3 * (72 * m + 28) + 10 * x^4)

private def lowStepSum (m : ℝ) (i : ℕ) : ℝ :=
  let x : ℝ := i
  x * (x + 1) * (x + 2) *
    (180 * m^2 + 60 * m - 4 - x * (180 * m + 24) + 48 * x^2)

private lemma low_size (m : ℕ) :
    60 * sizeForm m (lowCoeff m) =
      (m : ℝ) * (m + 1 : ℝ) * (13 * (m : ℝ)^4 + 49 * (m : ℝ)^3
        + 51 * (m : ℝ)^2 + (9 * (m : ℝ) - 2)) := by
  rw [sizeForm, mul_sum]
  calc
    _ = ∑ i ∈ range m, (lowNormSum m (i + 1) - lowNormSum m i) := by
      apply sum_congr rfl
      intro i _
      simp only [lowNormSum, lowCoeff, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by
      rw [sum_range_sub]
      simp only [lowNormSum, Nat.cast_zero]
      ring

private lemma low_step (m : ℕ) :
    60 * stepForm m (lowCoeff m) =
      (m : ℝ) * (m + 1 : ℝ) * (m + 2 : ℝ) * (48 * (m : ℝ)^2 + 36 * (m : ℝ) - 4) := by
  rw [stepForm, mul_sum]
  calc
    _ = ∑ i ∈ range m, (lowStepSum m (i + 1) - lowStepSum m i) := by
      apply sum_congr rfl
      intro i _
      simp only [lowStepSum, lowCoeff, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by
      rw [sum_range_sub]
      simp only [lowStepSum, Nat.cast_zero]
      ring

/-- This quadratic profile gives a quotient strictly below 48/(13m). -/
theorem low_trial (m : ℕ) (hm : 256 ≤ m) :
    ∃ c : ℕ → ℝ, c m = 0 ∧ 0 < sizeForm m c ∧ 13 * m * stepForm m c < 48 * sizeForm m c := by
  have hm' : (256 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 0 < (m : ℝ) := by linarith
  refine ⟨lowCoeff m, by simp [lowCoeff], ?_, ?_⟩
  · have h₂ : 0 < 9 * (m : ℝ) - 2 := by linarith
    apply pos_of_mul_pos_right _ (show (0 : ℝ) ≤ 60 by norm_num)
    rw [low_size]
    positivity
  · have h₂ : 0 < 536 * (m : ℝ) - 96 := by linarith
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ (show (0 : ℝ) ≤ 60 by norm_num)
    rw [mul_sub, mul_left_comm (60 : ℝ) 48, mul_left_comm (60 : ℝ) (13 * m), low_size, low_step]
    have gap : 0 < (m : ℝ) * (m + 1 : ℝ) *
        (636 * (m : ℝ)^3 + 1564 * (m : ℝ)^2 + (536 * (m : ℝ) - 96)) := by positivity
    linarith only [gap]

end Threshold
