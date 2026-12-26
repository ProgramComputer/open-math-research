import WaveEnergy

noncomputable section
namespace CellAverage

def legSize (n : ℕ) := (n:ℝ)*(n+1)

theorem leg_values (n : ℕ) (x : ℝ) :
    (1-x^2)*rowVal (diffRow (diffRow (legendre n))) x -
    2*x*rowVal (diffRow (legendre n)) x + legSize n * rowVal (legendre n) x = 0 := by
  have e := (leg_degree n).row
  rw [diff_second]
  unfold rowVal diffRow
  rw [← e.scale,← e.scale,← e.scale,← e.sub,← e.add]
  refine Eq.trans ?_ (leg_ode n (fun i => x^i))
  apply congrArg (legendre n)
  funext i
  rcases i with _ | _ | i <;> simp [legOperator,legSize,pow_succ] <;> ring

def legFactor := rowMul (linRow 1 1) (linRow 1 (-1))

theorem legFactor_degree : RowDegree 2 legFactor :=
  (linear_degree 1 1).mul (linear_degree 1 (-1))

theorem legFactor_val (x : ℝ) : rowVal legFactor x = 1-x^2 := by
  unfold legFactor
  rw [(linear_degree _ _).evalMul (linear_degree _ _)]
  simp only [rowVal,linRow,pow_zero,pow_one]
  ring

theorem legFactor_diff (x : ℝ) : rowVal (diffRow legFactor) x = -2*x := by
  unfold legFactor
  rw [diff_prod (linear_degree _ _) (linear_degree _ _)]
  simp [rowVal,diffRow,linRow]
  ring

def deficit (n : ℕ) : RowFn :=
  let f := legendre n
  joinRow (-legSize n) (-1) (rowMul f f) (rowMul legFactor (rowMul (diffRow f) (diffRow f)))

theorem deficit_degree (n : ℕ) : RowDegree (2+(n+n)) (deficit n) :=
  let d := leg_degree n
  ((d.mul d).mono (by omega : n+n ≤ 2+(n+n))).join (legFactor_degree.mul
    (d.diff.mul d.diff)) _ _

theorem deficit_diff (n : ℕ) (x : ℝ) :
    rowVal (diffRow (deficit n)) x = -2*x*(rowVal (diffRow (legendre n)) x)^2 := by
  let f := legendre n
  have hf := leg_degree n
  change (-legSize n)*rowVal (diffRow (rowMul f f)) x +
      -1*rowVal (diffRow (rowMul legFactor (rowMul (diffRow f) (diffRow f)))) x = _
  rw [diff_prod hf hf,diff_prod legFactor_degree (hf.diff.mul hf.diff),
    legFactor_diff,legFactor_val,hf.diff.evalMul hf.diff,diff_prod hf.diff hf.diff]
  linarith only [congrArg (fun r => r * rowVal (diffRow f) x) (leg_values n x)]

theorem deficit_val (n : ℕ) (x : ℝ) :
    rowVal (deficit n) x = -legSize n * (rowVal (legendre n) x)^2 -
      (1-x^2)*(rowVal (diffRow (legendre n)) x)^2 := by
  let f := legendre n
  have hf := leg_degree n
  change (-legSize n)*rowVal (rowMul f f) x +
      -1*rowVal (rowMul legFactor (rowMul (diffRow f) (diffRow f))) x = _
  rw [hf.evalMul hf,legFactor_degree.evalMul (hf.diff.mul hf.diff),legFactor_val,
    hf.diff.evalMul hf.diff]
  ring

theorem trace_energy (n : ℕ) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    legSize n * (rowVal (legendre n) x)^2 +
      (1-x^2)*(rowVal (diffRow (legendre n)) x)^2 ≤ legSize n := by
  have t := (deficit_degree n).decreasing hi (fun v hv _ => by
    rw [deficit_diff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (lo.trans hv)) (sq_nonneg _))
  have z : rowVal (legendre n) 1 = 1 := legendre_one n
  rw [deficit_val,deficit_val,z] at t
  linarith only [t]

end CellAverage
