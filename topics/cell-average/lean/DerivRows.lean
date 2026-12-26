import WaveEquation

noncomputable section
namespace CellAverage
variable {n k : ℕ} {f g : RowFn}

def diffRow (f : RowFn) : RowFn := fun w => f (fun i => (i:ℝ)*w (i-1))

theorem RowDegree.diff (hf : RowDegree n f) : RowDegree n (diffRow f) :=
  hf.applyRow _ (fun i hi => (row_atom (by omega : i-1 ≤ n)).times _)

theorem diff_prod (hf : RowDegree n f) (hg : RowDegree k g) (x : ℝ) :
    rowVal (diffRow (rowMul f g)) x =
      rowVal (diffRow f) x * rowVal g x + rowVal f x * rowVal (diffRow g) x := by
  rw [← hf.diff.evalMul hg,← hf.evalMul hg.diff]
  unfold rowVal rowMul diffRow
  rw [← hf.row.add]
  apply congrArg f
  funext i
  rw [← hg.row.scale,← hg.row.add]
  apply congrArg g
  funext j
  cases i with
  | zero => simp
  | succ i =>
    cases j with
    | zero => simp
    | succ j =>
      dsimp only
      rw [show (i+1)+(j+1)-1 = i+(j+1) by omega,
        show (i+1)+((j+1)-1) = i+(j+1) by omega]
      simp
      ring

theorem diff_second (f : RowFn) (x : ℝ) :
    rowVal (diffRow (diffRow f)) x = f (fun i => (i:ℝ)*(i-1)*x^(i-2)) := by
  unfold rowVal diffRow
  apply congrArg f
  funext i
  cases i <;> simp [mul_assoc]

def joinRow (a b : ℝ) (f g : RowFn) : RowFn := fun w => a*f w+b*g w

theorem RowDegree.join (hf : RowDegree n f) (hg : RowDegree n g) (a b : ℝ) :
    RowDegree n (joinRow a b f g) := (hf.times a).sum (hg.times b)

def linRow (a b : ℝ) : RowFn := fun w => a*w 0 + b*w 1

theorem linear_degree (a b : ℝ) : RowDegree 1 (linRow a b) :=
  (row_atom (Nat.zero_le 1)).join (row_atom le_rfl) a b

def affinePowers (a b : ℝ) : ℕ → RowFn
  | 0 => fun w => w 0
  | i+1 => rowMul (affinePowers a b i) (linRow a b)

theorem affine_degree (a b : ℝ) (i : ℕ) : RowDegree i (affinePowers a b i) := by
  induction i with
  | zero => exact row_atom le_rfl
  | succ i ih => exact ih.mul (linear_degree a b)

theorem affine_val (a b x : ℝ) (i : ℕ) :
    rowVal (affinePowers a b i) x = (a+b*x)^i := by
  induction i with
  | zero => simp [rowVal,affinePowers]
  | succ i ih =>
    rw [affinePowers,(affine_degree a b i).evalMul (linear_degree a b),ih,pow_succ]
    simp [rowVal,linRow]

theorem affine_diff (a b x : ℝ) (i : ℕ) :
    rowVal (diffRow (affinePowers a b i)) x = b*((i:ℝ)*(a+b*x)^(i-1)) := by
  induction i with
  | zero => simp [rowVal,diffRow,affinePowers]
  | succ i ih =>
    rw [affinePowers,diff_prod (affine_degree a b i) (linear_degree a b),ih,affine_val]
    have v : rowVal (linRow a b) x = a+b*x := by simp [rowVal,linRow]
    have t : rowVal (diffRow (linRow a b)) x = b := by simp [rowVal,diffRow,linRow]
    rw [v,t]
    cases i <;> simp [pow_succ]
    ring

end CellAverage
