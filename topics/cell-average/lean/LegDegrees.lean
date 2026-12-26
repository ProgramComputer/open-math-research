import LegendreData

noncomputable section
namespace CellAverage

variable {n k : ℕ} {f : RowFn}

theorem row_atom {i : ℕ} (e : i ≤ k) : RowDegree k (fun w => w i) := by
  change Degree k (fun w => w i 0)
  simpa only [one_mul,add_zero] using
    (Degree.step i 0 1 (by omega : i+0 ≤ k) Degree.zero)

theorem RowDegree.sum (h : RowDegree k f) {g} (e : RowDegree k g) :
    RowDegree k (fun w => f w + g w) := h.rowX.plus e.rowX

theorem RowDegree.times (h : RowDegree k f) (c : ℝ) :
    RowDegree k (fun w => c*f w) := h.rowX.constMul c

theorem RowDegree.applyRow (h : RowDegree n f) (u : (ℕ → ℝ) → ℕ → ℝ)
    (d : ∀ i ≤ n, RowDegree k (fun w => u w i)) :
    RowDegree k (fun w => f (u w)) := by
  have aux {p : Poly} (hp : Degree n p) :
      RowDegree k (fun w => p (fun i _ => u w i)) := by
    induction hp with
    | zero => exact Degree.zero
    | step i j c ij _ ih => exact ((d i (by omega)).times c).sum ih
  exact aux h.rowX

theorem leg_degree (n : ℕ) : RowDegree n (legendre n) := by
  induction n with
  | zero => exact row_atom le_rfl
  | succ n ih =>
    rw [legendre]
    apply ih.applyRow (raiseTerm n)
    intro i e
    have g := row_atom (k:=n+1) (i:=i+1) (by omega)
    have h := row_atom (k:=n+1) (i:=i-1) (by omega)
    simpa only [raiseTerm,neg_one_mul,sub_eq_add_neg] using
      g.sum ((g.sum (h.times (-1))).times ((i:ℝ)/((n:ℝ)+1)))

theorem der_degree (n : ℕ) : RowDegree n (legD n) := by
  apply (leg_degree (n+1)).applyRow (fun w i => (i:ℝ)*w (i-1))
  intro i h
  exact (row_atom (by omega : i-1 ≤ n)).times i

theorem tilted_degree (n : ℕ) (h : ℝ) : RowDegree n (tilted n h) :=
  ((leg_degree n).times (1-h*capacity n)).sum ((der_degree n).times h)

theorem leg_normalized (n : ℕ) : legendre n (fun _ => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change legendre n (raiseTerm n (fun _ => 1)) = _
    rw [show raiseTerm n (fun _ => 1) = fun _ => 1 by funext; simp [raiseTerm]]
    exact ih

end CellAverage
