import Reproduce

noncomputable section
namespace CellAverage

variable {m n : ℕ} {c d : ℝ}

theorem tensor_trace (a b i j : ℕ) (c d : ℝ) :
    tensorRow (endKernel a c) (endKernel b d) (edgeTable i j) =
      (endPt (a+i) * endPt (b+j)) *
      tensorRow (endKernel a c) (endKernel b d) (fun _ _ => 1) := by
  have v := tensor_value (end_degree a c).row (end_degree b d).row (fun _ => 1) (fun _ => 1)
  simp only [one_mul] at v
  unfold edgeTable
  rw [v,tensor_value (end_degree _ _).row (end_degree _ _).row
    (fun x => endPt (x+i)) (fun y => endPt (y+j))]
  rw [end_endpoint,end_endpoint]
  ring

theorem kernel_trace (i j : ℕ) (c d : ℝ) (le : 2*m ≤ n) :
    rowsTo n c d m (edgeTable i j) =
      (endPt i * endPt (n+j)) * rowsTo n c d m (fun _ _ => 1) := by
  induction m with
  | zero => simp only [rowsTo,tensor_trace,zero_add]
  | succ m ih =>
    simp only [rowsTo,ih (by omega),tensor_trace]
    rw [end_move (2*(m+1)) 0 i (by omega),end_move (2*m) 0 i (by omega),
      zero_add,end_move (n-2*(m+1)) n j (by omega)]
    ring

theorem corner_trace (c d : ℝ) (odd : n%2 = 1) (i j : ℕ) :
    cornerKernel n c d (edgeTable i (j+1)) =
      (endPt i * endPt j) * val (cornerKernel n c d) 1 1 := by
  unfold val cornerKernel
  simp only [one_pow,one_mul]
  rw [kernel_trace i (j+1) c d (by omega)]
  have e : endPt (n+(j+1)) = endPt j := by
    unfold endPt
    split_ifs <;> first | rfl | omega
  rw [e]

end CellAverage
