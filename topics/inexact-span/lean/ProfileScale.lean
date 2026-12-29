import Benchmark
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scale of the intercepts

The first identity below fixes the cost of satisfying all tolerances.
The second evaluates the final intercept relative to the conjectured rate.
We factor powers before raising the scale to 1 + q to keep the case q = 0
in the same computation.
-/

noncomputable section
namespace Inexact.Profile

def scale (κ D q m α p : ℝ) : ℝ :=
  (κ ^ (1 / (1 + q)) * D ^ (2 / (1 + q))) /
    (m ^ (1 / (1 + q)) * q ^ (q / (1 + q)) * ((1 + q) ^ p * α ^ p))

theorem qpow_pos {q : ℝ} (hq : 0 ≤ q) : 0 < q ^ q := by
  rcases hq.eq_or_lt with hz | hp
  · subst q
    simp
  · exact Real.rpow_pos_of_pos hp _

theorem scale_pos {κ D q m α p : ℝ} (hκ : 0 < κ) (hD : 0 < D)
    (hq : 0 ≤ q) (hm : 0 < m) (hα : 0 < α) :
    0 < scale κ D q m α p := by
  have hqq : 0 < q ^ (q / (1 + q)) := by
    rcases hq.eq_or_lt with hz | hp
    · subst q
      simp
    · exact Real.rpow_pos_of_pos hp _
  unfold scale
  positivity

private theorem power_cancel {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (y : ℝ) :
    (x ^ (y / d)) ^ d = x ^ y := by
  rw [← Real.rpow_mul hx, div_mul_cancel₀ _ hd.ne']

theorem scale_power {κ D q m α p : ℝ} (hκ : 0 < κ) (hD : 0 < D)
    (hq : 0 ≤ q) (hm : 0 < m) (hα : 0 < α) (hpq : p = (1 - q) / (1 + q)) :
    (scale κ D q m α p) ^ (1 + q) =
      κ * D ^ 2 / (m * q ^ q * ((1 + q) * α) ^ (1 - q)) := by
  have hd : 0 < 1 + q := by positivity
  subst p
  unfold scale
  rw [Real.div_rpow (by positivity) (by positivity) (1 + q)]
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  rw [power_cancel hκ.le hd, power_cancel hD.le hd, power_cancel hm.le hd,
    power_cancel hq hd, power_cancel hd.le hd, power_cancel hα.le hd,
    Real.rpow_one, Real.rpow_one, Real.rpow_two, Real.mul_rpow hd.le hα.le]

/-- At position r the penalty bound reduces to r + 1 ≤ αr. -/
theorem slope_bound {κ D q m α p r : ℝ} (hκ : 0 < κ) (hD : 0 < D)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hm : 0 < m) (hα : 0 < α)
    (hpq : p = (1 - q) / (1 + q)) (hr : 0 < r) (hshift : r + 1 ≤ α * r) :
    let b := scale κ D q m α p / r ^ p
    q ^ q * (b * Real.sqrt m / D) ^ 2 / κ ≤
      (b / ((1 + q) * (r + 1))) ^ (1 - q) := by
  let b := scale κ D q m α p / r ^ p
  have hd : 0 < 1 + q := by positivity
  have hC : 0 < scale κ D q m α p := scale_pos hκ hD hq hm hα
  have hb : 0 < b := div_pos hC (Real.rpow_pos_of_pos hr p)
  have hbpow : b ^ (1 + q) =
      κ * D ^ 2 / (m * q ^ q * (((1 + q) * α) * r) ^ (1 - q)) := by
    unfold b
    rw [Real.div_rpow hC.le (Real.rpow_nonneg hr.le p),
      scale_power hκ hD hq hm hα hpq, ← Real.rpow_mul hr.le,
      show p * (1 + q) = 1 - q from (eq_div_iff hd.ne').mp hpq,
      Real.mul_rpow (mul_pos hd hα).le hr.le, div_div, mul_assoc (m * q ^ q)]
  have hb2 : b ^ 2 = b ^ (1 + q) * b ^ (1 - q) := by
    rw [← Real.rpow_add hb, show 1 + q + (1 - q) = (2 : ℝ) by ring, Real.rpow_two]
  change q ^ q * (b * Real.sqrt m / D) ^ 2 / κ ≤
    (b / ((1 + q) * (r + 1))) ^ (1 - q)
  calc
    q ^ q * (b * Real.sqrt m / D) ^ 2 / κ =
        (b / (((1 + q) * α) * r)) ^ (1 - q) := by
      have hqq := qpow_pos hq
      have hden := Real.rpow_pos_of_pos (mul_pos (mul_pos hd hα) hr) (1 - q)
      rw [div_pow, mul_pow, Real.sq_sqrt hm.le, hb2, hbpow,
        Real.div_rpow hb.le (mul_pos (mul_pos hd hα) hr).le]
      field_simp <;> ring
    _ ≤ _ := by
      refine Real.rpow_le_rpow (by positivity) ?_ (sub_nonneg.mpr hq')
      apply div_le_div_of_nonneg_left hb.le (by positivity)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hshift hd.le

/-- The shift contributes the factor α raised to the power p twice. -/
theorem last_intercept {κ D q α p : ℝ} {m : ℕ} (hq : 0 ≤ q)
    (hm : 0 < (m : ℝ)) (hα : 0 < α) (hpq : p = (1 - q) / (1 + q)) :
    scale κ D q m α p / ((m : ℝ) * α) ^ p =
      benchmark κ D q m / (α ^ p) ^ 2 := by
  have hd : 0 < 1 + q := by positivity
  have hneg : (q - 1) / (1 + q) = -p := by rw [hpq]; ring
  have hsum : (2 - q) / (1 + q) = 1 / (1 + q) + p := by rw [hpq]; ring
  unfold scale benchmark
  rw [hneg, hsum, Real.rpow_neg hd.le, Real.rpow_add hm, Real.mul_rpow hm.le hα.le]
  simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
  ring

end Inexact.Profile
