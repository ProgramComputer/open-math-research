import DerTrial

noncomputable section
namespace CellAverage

variable {n m : ℕ} {f g : RowFn}

theorem capacity_pos (n : ℕ) : 0 < capacity n := by unfold capacity;positivity

theorem capacity_step (n : ℕ) : capacity n ≤ capacity (n+1) := by
  unfold capacity
  push_cast
  linarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg n]

theorem row_norm_pos (hf : RowDegree n f) (h : f ≠ 0) : 0 < rowMul f f moment := by
  refine moment_positive (n+n) _ (hf.mul hf) (hf.mul_ne_zero hf h h) ?_
  intro x _
  rw [hf.evalMul hf]
  exact mul_self_nonneg _

theorem row_norm (hf : RowDegree n f) : 0 ≤ rowMul f f moment := by
  by_cases e : f = 0
  · subst f; exact le_rfl
  exact (row_norm_pos hf e).le

theorem end_pair (n : ℕ) (hf : Row f) :
    rowMul f f endPt = endpointRow (n+1) f ^ 2 + endpointRow n f ^ 2 := by
  have e (i j : ℕ) : endPt (i+j) =
      endPt (n+1+i)*endPt (n+1+j) + endPt (n+i)*endPt (n+j) := by
    unfold endPt
    split_ifs <;> first | omega | ring
  have s (i : ℕ) : f (fun j => endPt (i+j)) =
      endpointRow (n+1) f * endPt (n+1+i) + endpointRow n f * endPt (n+i) := by
    simp_rw [e i]
    rw [hf.add,hf.scale,hf.scale]
    unfold endpointRow
    ring
  unfold rowMul
  simp_rw [s]
  rw [hf.add,hf.scale,hf.scale]
  simp only [endpointRow,pow_two]

def removeRow (f : RowFn) (n : ℕ) : RowFn := fun w =>
  f w + (-(endpointRow n f)/capacity n) * legD n w

theorem RowDegree.remove (hf : RowDegree m f) (hle : n ≤ m) :
    RowDegree m (removeRow f n) :=
  hf.sum (((der_degree n).mono hle).times _)

theorem norm_sum (hf : Row f) (hg : Row g) (c : ℝ) :
    let p : RowFn := fun w => f w + c * g w
    rowMul p p moment = rowMul f f moment + 2*c*rowMul f g moment +
      c^2 * rowMul g g moment := by
  dsimp only [rowMul]
  have e := hf.inner_symm hg moment
  unfold rowMul at e
  rw [hf.add,hg.add,hf.scale,hg.scale,← e]
  ring

theorem remove_norm (hf : RowDegree m f) (le : m ≤ n+1) :
    capacity n * rowMul f f moment = endpointRow n f ^ 2 +
      capacity n * rowMul (removeRow f n) (removeRow f n) moment := by
  have h := norm_sum hf.row (der_degree n).row (-(endpointRow n f)/capacity n)
  dsimp only at h
  rw [pair_der hf le,pair_der (der_degree n) (show n ≤ n+1 by omega),endpoint_der] at h
  have nz := (capacity_pos n).ne'
  unfold removeRow
  rw [h,show endPt (n+n) = 1 by simp [endPt,show (n+n)%2=0 by omega]]
  field_simp
  ring

theorem row_trace (n : ℕ) (hf : RowDegree (n+1) f) :
    rowMul f f endPt ≤ capacity (n+1) * rowMul f f moment := by
  let p := removeRow f (n+1)
  have dp : RowDegree (n+1) p := hf.remove le_rfl
  have e : endpointRow n p = endpointRow n f := by
    have z := endpoint_der (n+1) n
    rw [show endPt (n+1+n) = 0 by simp [endPt,show (n+1+n)%2≠0 by omega],zero_mul] at z
    change endpointRow n f + _ * endpointRow n (legD (n+1)) = _
    rw [z,mul_zero,add_zero]
  rw [end_pair n hf.row,remove_norm hf (show n+1 ≤ n+1+1 by omega)]
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right (capacity_step n) (row_norm dp))
  rw [remove_norm dp le_rfl,e]
  exact le_add_of_nonneg_right (mul_nonneg (capacity_pos n).le (row_norm (dp.remove (by omega))))

end CellAverage
