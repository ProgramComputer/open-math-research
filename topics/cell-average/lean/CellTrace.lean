import MomentPositive

noncomputable section
namespace CellAverage
variable {p : Poly} {k : ℕ}

theorem Degree.integrate (hp : Degree k p) (v : ℕ → ℕ → ℝ → ℝ) (w : Table)
    (hv : ∀ i j, Avg (v i j) (w i j)) :
    Avg (fun x => p (fun i j => v i j x)) (p w) := by
  induction hp with
  | zero => exact Avg.zero
  | step i j a _ _ ih => exact ((hv i j).smul a).add ih

theorem endpoint_power (i : ℕ) : endPt i = ((1:ℝ)^i + (-1:ℝ)^i)/2 := by
  by_cases h : Even i
  · rw [h.neg_pow]
    norm_num [endPt,Nat.even_iff.mp h]
  · rw [(Nat.not_even_iff_odd.mp h).neg_pow]
    norm_num [endPt,mt Nat.even_iff.mpr h]

theorem Degree.avg_pair (hp : Degree k p) (x y u v : ℝ) :
    p (fun i j => (x^i*y^j+u^i*v^j)/2) = (val p x y + val p u v)/2 := by
  unfold val
  simp_rw [div_eq_inv_mul]
  rw [hp.scale, hp.add]

theorem edgeX_nonneg (hp : positive k p) : 0 ≤ edgeX p := by
  apply (hp.1.integrate (fun i j y => endPt i * y^j) (fun i j => endPt i * moment j)
    (fun i j => (Avg.power j).smul (endPt i))).nonneg
  intro y a b
  simp_rw [endpoint_power,div_mul_eq_mul_div,add_mul]
  rw [hp.1.avg_pair]
  exact div_nonneg (add_nonneg
    (hp.2 1 y (by norm_num) le_rfl a b)
    (hp.2 (-1) y le_rfl (by norm_num) a b)) (by norm_num)

theorem edgeY_nonneg (hp : positive k p) : 0 ≤ edgeY p := by
  apply (hp.1.integrate (fun i j x => x^i * endPt j) (fun i j => moment i * endPt j)
    (fun i j => by
      simpa only [mul_comm (endPt j)] using (Avg.power i).smul (endPt j))).nonneg
  intro x a b
  simp_rw [endpoint_power, ← mul_div_assoc,mul_add]
  rw [hp.1.avg_pair]
  exact div_nonneg (add_nonneg
    (hp.2 x 1 a b (by norm_num) le_rfl)
    (hp.2 x (-1) a b le_rfl (by norm_num))) (by norm_num)


theorem boundary_nonneg {θ : ℝ} (hp : positive k p) (a : -1 ≤ θ) (b : θ ≤ 1) :
    0 ≤ boundary θ p :=
  add_nonneg (mul_nonneg (by linarith only [a] : 0 ≤ 1+θ) (edgeX_nonneg hp))
    (mul_nonneg (sub_nonneg.mpr b) (edgeY_nonneg hp))

theorem area_nonneg (hp : positive k p) : 0 ≤ area p := by
  apply (hp.1.integrate (fun i j x => x^i * moment j) (fun i j => moment i * moment j)
    (fun i j => by simpa only [mul_comm (moment j)] using (Avg.power i).smul (moment j))).nonneg
  intro x a b
  apply (hp.1.integrate (fun i j y => x^i * y^j) (fun i j => x^i * moment j)
    (fun i j => (Avg.power j).smul (x^i))).nonneg
  exact fun y c d => hp.2 x y a b c d

end CellAverage
