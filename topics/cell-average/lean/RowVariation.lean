import ChangeRows

noncomputable section
namespace CellAverage
variable {n : ℕ} {f : RowFn}

theorem mean_derivative (hf : RowDegree n f) :
    diffRow f moment = (rowVal f 1 - rowVal f (-1))/2 := by
  unfold rowVal diffRow
  rw [div_eq_mul_one_div, mul_comm,← hf.row.sub,← hf.row.scale]
  apply congrArg f
  funext i
  cases i with
  | zero => simp
  | succ j =>
    have h : (j:ℝ)+1 ≠ 0 := by positivity
    simp only [moment,Nat.add_sub_cancel,endpoint_power,pow_succ,Nat.cast_succ]
    field_simp
    ring

theorem RowDegree.decreasing (hf : RowDegree n f) {x y : ℝ} (e : x ≤ y)
    (h : ∀ t, x ≤ t → t ≤ y → rowVal (diffRow f) t ≤ 0) :
    rowVal f y ≤ rowVal f x := by
  let a := (x+y)/2
  let b := (y-x)/2
  have hb : 0 ≤ b := by unfold b;linarith
  have lo : a+b*(-1) = x := by unfold a b;ring
  have hi : a+b*1 = y := by unfold a b;ring
  have u := (hf.change a b).diff.times (-1)
  have v := (mean_row u).nonneg (by
    intro t ht gt
    change 0 ≤ -1 * rowVal (diffRow (changeRow a b f)) t
    rw [change_diff hf]
    have w := h (a+b*t)
      (lo ▸ (add_le_add_right (mul_le_mul_of_nonneg_left ht hb) a))
      ((add_le_add_right (mul_le_mul_of_nonneg_left gt hb) a).trans_eq hi)
    simpa using mul_nonpos_of_nonneg_of_nonpos hb w)
  change 0 ≤ -1 * diffRow (changeRow a b f) moment at v
  rw [mean_derivative (hf.change a b), change_val, change_val, hi, lo] at v
  linarith

end CellAverage
