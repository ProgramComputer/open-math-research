import SidesTest
import WaveBound

/-! Separate the first one or two terms from the weighted sum.
Only the term of degree two requires the weaker lower bound. -/
noncomputable section
namespace CellAverage
open Finset

theorem sideWave_zero (y : ℝ) : sideWave 0 y = 1 := by
  norm_num [sideWave,capacity,legD,rowVal,legendre,raiseTerm]

theorem sideWave_quarter (hw : WaveBound) {j : ℕ} (hj : 0 < j) {y : ℝ} (hy : |y| ≤ 1) :
    (-1:ℝ)/4 ≤ sideWave (2*j) y := by
  have z := hw (2*j) (by omega) (by omega) y hy
  apply le_trans _ z
  split <;> norm_num

theorem sideWave_sixth (hw : WaveBound) {j : ℕ} (hj : 2 ≤ j) {y : ℝ} (hy : |y| ≤ 1) :
    (-1:ℝ)/6 ≤ sideWave (2*j) y := by
  have z := hw (2*j) (by omega) (by omega) y hy
  rw [ite_eq_right (show 2*j ≠ 2 by omega)] at z
  exact z

theorem vQuarter (hw : WaveBound) {y : ℝ} (hy : |y| ≤ 1)
    {m : ℕ} {w : ℕ → ℝ} (pos : ∀ j ≤ m, 0 < w j)
    (total : (∑ j ∈ range (m+1), w j) = 1) :
    w 0 - (1-w 0)/4 ≤ ∑ j ∈ range (m+1), w j * sideWave (2*j) y := by
  have g : (∑ j ∈ range m, w (j+1)) * (-1/4) ≤
      ∑ j ∈ range m, w (j+1) * sideWave (2*(j+1)) y := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    exact mul_le_mul_of_nonneg_left (sideWave_quarter hw (by omega) hy) (pos _ (by omega)).le
  rw [sum_range_succ'] at total
  rw [sum_range_succ',mul_zero,sideWave_zero,mul_one]
  linarith only [total,g]

theorem vSixth (hw : WaveBound) {y : ℝ} (hy : |y| ≤ 1)
    {m : ℕ} {w : ℕ → ℝ} (hm : 0 < m) (pos : ∀ j ≤ m, 0 < w j)
    (total : (∑ j ∈ range (m+1), w j) = 1) :
    w 0 - (1-w 0)/6 - w 1/12 ≤ ∑ j ∈ range (m+1), w j * sideWave (2*j) y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have g : (∑ j ∈ range r, w (j+1+1)) * (-1/6) ≤
      ∑ j ∈ range r, w (j+1+1) * sideWave (2*(j+1+1)) y := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    exact mul_le_mul_of_nonneg_left (sideWave_sixth hw (by omega) hy) (pos _ (by omega)).le
  have a := mul_le_mul_of_nonneg_left
    (sideWave_quarter hw (show 0 < 1 by decide) hy) (pos 1 (by omega)).le
  rw [sum_range_succ',sum_range_succ',zero_add] at total
  rw [sum_range_succ',sum_range_succ',mul_zero,sideWave_zero,mul_one,zero_add]
  linarith only [total,g,a]

end CellAverage
