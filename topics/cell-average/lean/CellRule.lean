import CellTrace
import OpenTest
noncomputable section
namespace CellAverage
variable {k : ℕ} {p : Poly}

theorem Degree.residual (hp : Degree k p) (θ a : ℝ) :
    CellAverage.residual θ a p = p (CellAverage.mono θ a) := by
  induction hp with
  | zero => simp [CellAverage.residual,area,boundary,edgeX,edgeY]
  | step i j c _ _ ih =>
    dsimp only [CellAverage.residual,area,boundary,edgeX,edgeY] at ih ⊢
    rw [← ih]
    unfold CellAverage.mono
    ring

def signs (p : Poly) (x y : ℝ) :=
  (val p x y + val p (-x) y + val p x (-y) + val p (-x) (-y))/4

theorem Degree.signs_eq (hp : Degree k p) (x y : ℝ) :
    signs p x y = p (fun i j => (endPt i * endPt j) * (x^i*y^j)) := by
  have h (i j : ℕ) :
      endPt i * endPt j * (x^i*y^j) =
        (x^i*y^j + (-x)^i*y^j + x^i*(-y)^j + (-x)^i*(-y)^j)/4 := by
    simp_rw [endpoint_power,one_pow,neg_eq_neg_one_mul x,neg_eq_neg_one_mul y,mul_pow]
    ring
  unfold signs val
  simp_rw [h,div_eq_inv_mul]
  rw [hp.scale,hp.add,hp.add,hp.add]

theorem signs_nonneg (hp : Nonnegative p) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 ≤ signs p x y := by
  have g (u v : ℝ) (a : |u| ≤ 1) (b : |v| ≤ 1) := hp u v
    (abs_le.mp a).1 (abs_le.mp a).2 (abs_le.mp b).1 (abs_le.mp b).2
  have ux : |-x| ≤ 1 := (abs_neg x).trans_le hx
  have uy : |-y| ≤ 1 := (abs_neg y).trans_le hy
  unfold signs
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg
    (g x y hx hy) (g _ _ ux hy)) (g _ _ hx uy)) (g _ _ ux uy)) (by norm_num)

end CellAverage
