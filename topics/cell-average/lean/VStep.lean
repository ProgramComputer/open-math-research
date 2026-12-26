import VFormula

noncomputable section
namespace CellAverage

private theorem cleared_diff {k h P Q U V : ℝ} (hk : 0 < k) (hh : 0 < h) (hq : 0 < Q)
    (hu : 0 < U) (hv : 0 < V) (X Y : ℝ) :
    (1/h + X/(k*h^3*U) - Y/(k*h^3*V) - P/Q) * (k*h^3*Q*U*V) =
      k*(Q-h*P)*h^2*V*U + Q*(X*V - Y*U) := by
  field_simp
  ring

/-- An algebraic certificate for the increment of the corrected line. -/
theorem vDiff_lt {k h i j P Q : ℝ} {s : ℝ → ℝ → ℝ}
    (hk : 0 < k) (hh : 0 < h) (hi : 1 ≤ i) (hj : 1 ≤ j) (hq : 0 < Q)
    (cert : 0 < vDiff k s h i j P Q) :
    P/Q < vH k s h i (j-1) - vH k s h (i-1) j := by
  have u : 0 < vC i (j-1) := by
    rw [vC,sub_add_cancel]
    exact mul_pos (by linarith only [hi]) (by linarith only [hj])
  have v : 0 < vC (i-1) j := by
    rw [vC,sub_add_cancel]
    exact mul_pos (by linarith only [hi]) (by linarith only [hj])
  have z := cleared_diff (P:=P) hk hh hq u v (i*(j-1)*s i (j-1)) ((i-1)*j*s (i-1) j)
  rw [vDiff,← z] at cert
  have g := pos_of_mul_pos_left cert (by positivity)
  apply sub_pos.mp
  unfold vH
  apply g.trans_eq
  ring

theorem vScale_lt {k h i j u v A B w : ℝ} {s : ℝ → ℝ → ℝ}
    (hw : w ≤ A/B) (hk : 0 < k) (hh : 0 < h) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hu : 0 < u) (hv : 0 < v) (hb : 0 < B)
    (cert : 0 < vDiff k s h i j (u*A) (v*B)) :
    w < v/u * (vH k s h i (j-1) - vH k s h (i-1) j) := by
  apply hw.trans_lt
  have z := mul_lt_mul_of_pos_left (vDiff_lt hk hh hi hj (mul_pos hv hb) cert) (div_pos hv hu)
  rw [div_mul_div_comm,show v*(u*A) = u*(v*A) by ring,
    mul_div_mul_left _ _ hu.ne',mul_div_mul_left _ _ hv.ne'] at z
  exact z

end CellAverage
