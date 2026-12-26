import OddEdge
import SideSum
import VLower

noncomputable section
namespace CellAverage
open Finset

/-- Swapping c and d puts the x coordinate into the varying slot of
the side formula. No normalization is needed for this identity. -/
theorem odd_kernel_side (n : ℕ) (c d x : ℝ) :
    c*d*val (cornerKernel n c d) x 1 =
      ∑ j ∈ range (n/2+1), sideWeight n d c j * sideWave (2*j) x := by
  rw [mul_comm c d,← qKernel_side]
  simp only [val,qKernel,swap,one_pow,one_mul,mul_one]

/-- Subtract the value at the corner before estimating. The constant
wave drops out, leaving exactly the indices in the odd sum estimate. -/
theorem odd_loss {n : ℕ} (odd : n%2 = 1) (c d x : ℝ) {y : ℝ} (hy : |y| = 1) :
    val (oddAux n c d) x y =
      1-∑ t ∈ range (n/2), sideWeight n d c (t+1) * (1-sideWave (2*(t+1)) x) := by
  rw [odd_edge odd c d x hy,odd_kernel_side,odd_kernel_side,sub_add_eq_add_sub,← sub_sub_eq_add_sub]
  congr 1
  rw [← sum_sub_distrib,sum_range_succ',mul_zero,sideWave_zero,sideWave_zero,
    sub_self,add_zero]
  apply sum_congr rfl
  intro t _
  rw [sideWave_one,mul_sub]

end CellAverage
