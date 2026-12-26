import ScaleWave
import RowVariation

noncomputable section
namespace CellAverage
variable {n : ℕ} {K : ℝ} {f : RowFn}

def factorRow (K : ℝ) := rowMul (linRow 0 1) (linRow 1 (-1/K))

def energyRow (K : ℝ) (f : RowFn) :=
  joinRow 1 1 (rowMul f f) (rowMul (factorRow K) (rowMul (diffRow f) (diffRow f)))

theorem factor_degree (K : ℝ) : RowDegree 2 (factorRow K) :=
  (linear_degree 0 1).mul (linear_degree 1 (-1/K))

theorem factor_value (K v : ℝ) : rowVal (factorRow K) v = v*(1-v/K) := by
  unfold factorRow
  rw [(linear_degree 0 1).evalMul (linear_degree 1 (-1/K))]
  simp only [rowVal,linRow,pow_zero,pow_one]
  ring

theorem factor_diff (K v : ℝ) : rowVal (diffRow (factorRow K)) v = 1-2*v/K := by
  unfold factorRow
  rw [diff_prod (linear_degree 0 1) (linear_degree 1 (-1/K))]
  simp [rowVal,diffRow,linRow]
  ring

theorem energy_degree (K : ℝ) (hf : RowDegree n f) : RowDegree (2+(n+n)) (energyRow K f) :=
  ((hf.mul hf).mono (by omega : n+n ≤ 2+(n+n))).join
    ((factor_degree K).mul (hf.diff.mul hf.diff)) _ _

theorem energy_value (K : ℝ) (hf : RowDegree n f) (v : ℝ) :
    rowVal (energyRow K f) v = (rowVal f v)^2+v*(1-v/K)*(rowVal (diffRow f) v)^2 := by
  change 1*rowVal (rowMul f f) v +
      1*rowVal (rowMul (factorRow K) (rowMul (diffRow f) (diffRow f))) v = _
  rw [hf.evalMul hf,(factor_degree K).evalMul (hf.diff.mul hf.diff),
    factor_value,hf.diff.evalMul hf.diff]
  ring

theorem energy_diff (hf : RowDegree n f) (h : waveOde K f) (v : ℝ) :
    rowVal (diffRow (energyRow K f)) v = -3*(1-2*v/K)*(rowVal (diffRow f) v)^2 := by
  change 1*rowVal (diffRow (rowMul f f)) v +
      1*rowVal (diffRow (rowMul (factorRow K) (rowMul (diffRow f) (diffRow f)))) v = _
  rw [diff_prod hf hf,diff_prod (factor_degree K) (hf.diff.mul hf.diff),
    factor_diff,factor_value,hf.diff.evalMul hf.diff,diff_prod hf.diff hf.diff]
  linarith only [congrArg (fun r => r * rowVal (diffRow f) v) (h v)]

end CellAverage
