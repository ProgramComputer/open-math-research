import Benchmark
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spacing and curvature of a coordinate profile

The spacing must absorb the cost of moving all the remaining mass to one
coordinate. The cost must also be large enough for the quadratic upper model.
The tangent inequality for a concave power and weighted AM-GM give these two
requirements separately.
-/

noncomputable section
namespace Inexact.Profile

theorem spacing {C r q p : ℝ} (hC : 0 < C) (hr : 0 < r) (hq : 0 ≤ q)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hpq : p = (1 - q) / (1 + q)) :
    (1 - q) * (C / r ^ p / ((1 + q) * (r + 1))) ≤
      C / r ^ p - C / (r + 1) ^ p := by
  have hr1 : 0 < r + 1 := by positivity
  have hq1 : 0 < 1 + q := by positivity
  have hpow := Real.rpow_pos_of_pos hr p
  have hpow' := Real.rpow_pos_of_pos hr1 p
  have hsmall : 1 / (r + 1) ≤ 1 := (div_le_iff₀ hr1).mpr (by linarith)
  have hstep : (r / (r + 1)) ^ p ≤ 1 + p * (-(1 / (r + 1))) := by
    rw [show r / (r + 1) = 1 + -(1 / (r + 1)) by field_simp <;> ring]
    exact rpow_one_add_le_one_add_mul_self (neg_le_neg hsmall) hp hp'
  have hnext : C / (r + 1) ^ p ≤
      C / r ^ p - (1 - q) * (C / r ^ p / ((1 + q) * (r + 1))) := by
    calc
      C / (r + 1) ^ p = (C / r ^ p) * (r / (r + 1)) ^ p := by
        rw [Real.div_rpow hr.le hr1.le]
        field_simp <;> ring
      _ ≤ (C / r ^ p) * (1 + p * (-(1 / (r + 1)))) :=
        mul_le_mul_of_nonneg_left hstep (div_pos hC hpow).le
      _ = _ := by
        have heq : p * (1 + q) = 1 - q := (eq_div_iff hq1.ne').mp hpq
        rw [← heq]
        field_simp <;> ring
  linarith only [hnext]

/-- The power bound on a slope gives all positive tolerances at once.
The case q = 0 is handled before dividing by q. -/
theorem all_tolerances {κ q a H : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hH : 0 < H)
    (hbound : q ^ q * a ^ 2 / κ ≤ H ^ (1 - q)) (δ : ℝ) (hδ : 0 < δ) :
    δ ^ q * a ^ 2 / κ ≤ (1 - q) * H + δ := by
  rcases hq.eq_or_lt with hzero | hpos
  · subst q
    simp only [Real.rpow_zero, sub_zero, Real.rpow_one, one_mul] at hbound ⊢
    exact hbound.trans (le_add_of_nonneg_right hδ.le)
  have hδq := div_pos hδ hpos
  have hqq := Real.rpow_pos_of_pos hpos q
  calc
    δ ^ q * a ^ 2 / κ = (δ / q) ^ q * (q ^ q * a ^ 2 / κ) := by
      rw [Real.div_rpow hδ.le hpos.le]
      rw [div_eq_mul_inv (q ^ q * a ^ 2) κ, div_eq_mul_inv (δ ^ q * a ^ 2) κ]
      rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hqq.ne']
    _ ≤ (δ / q) ^ q * H ^ (1 - q) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hδq.le _)
    _ ≤ q * (δ / q) + (1 - q) * H :=
      Real.geom_mean_le_arith_mean2_weighted hpos.le (sub_nonneg.mpr hq')
        hδq.le hH.le (by ring)
    _ = _ := by rw [mul_div_cancel₀ _ hpos.ne', add_comm]

end Inexact.Profile
