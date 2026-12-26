import DerivRows

noncomputable section
namespace CellAverage
variable {n k : ℕ} {f g : RowFn}

def changeRow (a b : ℝ) (f : RowFn) : RowFn := fun w => f (fun i => affinePowers a b i w)

theorem RowDegree.change (hf : RowDegree n f) (a b : ℝ) : RowDegree n (changeRow a b f) :=
  hf.applyRow _ (fun i e => (affine_degree a b i).mono e)

theorem change_val (f : RowFn) (a b x : ℝ) :
    rowVal (changeRow a b f) x = rowVal f (a+b*x) := by
  apply congrArg f
  funext i
  exact affine_val _ _ _ i

theorem change_diff (hf : RowDegree n f) (a b x : ℝ) :
    rowVal (diffRow (changeRow a b f)) x = b * rowVal (diffRow f) (a+b*x) := by
  rw [show rowVal (diffRow f) (a+b*x) = f (fun i => (i:ℝ)*(a+b*x)^(i-1)) from rfl,
    ← hf.row.scale]
  apply congrArg f
  funext i
  exact affine_diff _ _ _ i

theorem mean_row (hf : RowDegree n f) : Avg (rowVal f) (f moment) :=
  hf.rowX.integrate (fun i _ x => x^i) (fun i _ => moment i) (fun i _ => Avg.power i)

theorem zero_of_values (hf : RowDegree n f) (h : ∀ x, rowVal f x = 0) : f = 0 := by
  by_contra ne
  have u := ((hf.mul hf).times (-1))
  have t := (mean_row u).nonneg (by
    intro x _ _
    change 0 ≤ -1 * rowVal (rowMul f f) x
    rw [hf.evalMul hf,h]
    norm_num)
  linarith only [t,row_norm_pos hf ne]

theorem change_diff_eq (hf : RowDegree n f) (a b : ℝ) :
    diffRow (changeRow a b f) = fun w => b * changeRow a b (diffRow f) w := by
  have h := ((hf.change a b).diff).join (hf.diff.change a b) 1 (-b)
  have e := zero_of_values h (by
    intro x
    change 1 * rowVal (diffRow (changeRow a b f)) x +
      -b * rowVal (changeRow a b (diffRow f)) x = 0
    rw [change_val,change_diff hf]
    ring)
  funext w
  have z := congrFun e w
  simp only [joinRow,Pi.zero_apply] at z
  linarith only [z]

end CellAverage
