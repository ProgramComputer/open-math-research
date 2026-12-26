import SidesTest
import QValue
import RowTrace

/-!
The y kernel in rowsTo appears with opposite signs in consecutive
terms. Keep the last y kernel separate until the next term arrives.
-/
noncomputable section
namespace CellAverage
open Finset

theorem sideWave_one (j : ℕ) : sideWave j 1 = 1 := by
  have e : rowVal (legD j) 1 = capacity j := by
    simpa only [rowVal,legD,one_pow,mul_one] using leg_derivative j
  rw [sideWave,e,div_self (capacity_pos j).ne']

theorem endKernel_wave (j : ℕ) (h y : ℝ) :
    endKernel j h (fun i => y^i) = kernelValue j h * sideWave j y := by
  unfold endKernel kernelValue sideWave rowVal
  rw [div_mul_div_comm,mul_comm (capacity j),mul_div_mul_right _ _ (capacity_pos j).ne',
    one_div,div_eq_mul_inv,mul_comm]

theorem tensor_side (i j : ℕ) (c d y : ℝ) :
    tensorRow (endKernel i d) (endKernel j c) (fun k _ => y^k) =
      kernelValue i d * sideWave i y * kernelValue j c := by
  have t := tensor_value (end_degree i d).row (end_degree j c).row
    (fun k => y^k) (fun _ => 1)
  simpa only [mul_one,kernel_one,endKernel_wave] using t

theorem side_rows {m n : ℕ} (c d y : ℝ) (hm : m ≤ n/2) :
    c*d*rowsTo n d c m (fun k _ => y^k) =
    (∑ j ∈ range m, sideWeight n c d j * sideWave (2*j) y) +
    c*d*kernelValue (2*m) d * kernelValue (n-2*m) c * sideWave (2*m) y := by
  induction m with
  | zero =>
    simp only [rowsTo,tensor_side,range_zero,sum_empty,zero_add,mul_zero,Nat.sub_zero]
    ring
  | succ m ih =>
    simp only [rowsTo,tensor_side]
    rw [mul_sub,mul_add,ih (by omega),sum_range_succ]
    have w : sideWeight n c d m = c*d*kernelValue (2*m) d *
        (kernelValue (n-2*m) c - kernelValue (n-2*(m+1)) c) := by
      rw [sideWeight,ite_eq_right (show m ≠ n/2 by omega),
        show n-2*m-2 = n-2*(m+1) by omega]
    rw [w]
    ring

theorem qKernel_side (n : ℕ) (c d y : ℝ) :
    c*d*val (qKernel n c d) 1 y =
      ∑ j ∈ range (n/2+1), sideWeight n c d j * sideWave (2*j) y := by
  simp only [val,qKernel,swap,cornerKernel,one_pow,one_mul]
  rw [side_rows c d y le_rfl,sum_range_succ]
  simp only [sideWeight,ite_true,sub_zero]

end CellAverage
