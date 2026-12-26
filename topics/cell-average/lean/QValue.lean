import QKernelTest
import PairTensor

noncomputable section
namespace CellAverage
open Finset

theorem kernel_one (j : ℕ) (h : ℝ) :
    endKernel j h (fun _ => 1) = kernelValue j h := by
  have e : legD j (fun _ => 1) = capacity j := by
    simpa only [legD,mul_one] using leg_derivative j
  unfold endKernel kernelValue
  rw [e,one_div,div_eq_mul_inv,mul_comm]

theorem kernel_pair_one (i j : ℕ) (c d : ℝ) :
    tensorRow (endKernel i d) (endKernel j c) (fun _ _ => 1) =
      kernelValue i d * kernelValue j c := by
  have e := tensor_value (end_degree i d).row (end_degree j c).row
    (fun _ => 1) (fun _ => 1)
  simpa only [one_mul,kernel_one] using e

theorem rows_one (n m : ℕ) (c d : ℝ) :
    rowsTo n d c m (fun _ _ => 1) =
      ∑ i ∈ range (m+1), evenIncrement d i * kernelValue (n-2*i) c := by
  induction m with
  | zero => simp [rowsTo,kernel_pair_one,evenIncrement]
  | succ m ih =>
    simp only [rowsTo,ih,kernel_pair_one]
    rw [sum_range_succ (n:=m+1),evenIncrement]
    ring

theorem qKernel_one (n : ℕ) (c d : ℝ) :
    val (qKernel n c d) 1 1 = qSecular n c d := by
  simp only [val,qKernel,swap,cornerKernel,one_pow,one_mul,qSecular,rows_one]

end CellAverage
