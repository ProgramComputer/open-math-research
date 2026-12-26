import ScaleWave

noncomputable section
namespace CellAverage
variable {n : ℕ} {K : ℝ} {f : RowFn}

def taylorOp (K : ℝ) (f : RowFn) : RowFn := fun w =>
  f (fun i => (i:ℝ)*(i+1)*w (i-1)+(1-(i:ℝ)*(i+3)/K)*w i)

theorem op_degree (K : ℝ) (h : RowDegree n f) : RowDegree n (taylorOp K f) :=
  h.applyRow _ (fun i e =>
    ((row_atom (show i-1 ≤ n by omega)).times _).sum ((row_atom e).times _))

theorem op_zero (hf : RowDegree n f) (h : waveOde K f) : taylorOp K f = 0 := by
  apply zero_of_values (op_degree K hf)
  intro v
  have s := hf.row
  symm
  refine (h v).symm.trans ?_
  rw [diff_second]
  unfold rowVal diffRow taylorOp
  rw [← s.scale,← s.scale,← s.add,← s.add]
  apply congrArg f
  funext i
  rcases i with _ | _ | i <;> simp [pow_succ] <;> ring

theorem taylor_rec (hf : RowDegree n f) (h : waveOde K f) (i : ℕ) :
    (i+1:ℝ)*(i+2)*f (entry (i+1)) = - (1-(i:ℝ)*(i+3)/K)*f (entry i) := by
  rw [neg_mul]
  apply eq_neg_of_add_eq_zero_left
  have e := hf.row
  rw [← e.scale, ← e.scale, ← e.add]
  refine Eq.trans ?_ (congrFun (op_zero hf h) (entry i))
  apply congrArg f
  funext j
  cases j with
  | zero =>
    by_cases z : i = 0
    · subst i; simp [entry]
    simp [entry,Ne.symm z]
  | succ j =>
    by_cases eq : j = i
    · subst j
      simp [entry]
      ring_nf
      simp
    by_cases v : j+1=i
    · subst i; simp [entry]
    simp [entry,eq,v]

end CellAverage
