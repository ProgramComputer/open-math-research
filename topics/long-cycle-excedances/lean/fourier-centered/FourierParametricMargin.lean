import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances

/-- Real parts of the residue and contour errors may be charged to separate
norm budgets. -/
theorem fourier_two_error_margin {Y Z C S W : ℝ} {a v v' F G : ℂ}
    (hY : Y = a.re+v.re+W*F.re)
    (hZ : Z-C*Y = S*a.im+v'.re+W*G.re) (hW : 0 ≤ W) :
    |Y-a.re| ≤ ‖v‖+W*‖F‖ ∧
    |Z-C*Y-S*a.im| ≤ ‖v'‖+W*‖G‖ := by
  have realBoundary (J : ℂ) : |W*J.re| ≤ W*‖J‖ := by
    rw [abs_mul, abs_of_nonneg hW]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm J) hW
  rw [show Y-a.re = v.re+W*F.re by linarith only [hY],
    show Z-C*Y-S*a.im = v'.re+W*G.re by linarith only [hZ]]
  exact ⟨(abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm v) (realBoundary F)),
    (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm v') (realBoundary G))⟩

/-- Two errors inside the unit disk force the strict principal sine sign
at an old zero. -/
theorem fourier_sign_of_error_budgets {S Z E H : ℝ} {a : ℂ} (hS : 0 < S)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hdisc : E^2+H^2 < 1) (hunit : ‖a‖=1)
    (hold : |a.re| ≤ E) (hnext : |Z-S*a.im| ≤ H*S) :
    H < |a.im| ∧ 0 < Z*a.im := by
  have hc : a.re^2+a.im^2=1 := by
    have h := Complex.sq_norm a
    rw [hunit,one_pow,Complex.normSq_apply] at h
    nlinarith only [h]
  have hr := (sq_le_sq₀ (abs_nonneg a.re) hE).mpr hold
  rw [sq_abs] at hr
  have hi : H < |a.im| := by
    by_contra! h
    have him := (sq_le_sq₀ (abs_nonneg a.im) hH).mpr h
    rw [sq_abs] at him
    linarith only [hc,hr,him,hdisc]
  refine ⟨hi,?_⟩
  obtain ⟨hlo,hhi⟩ := abs_le.mp hnext
  rcases le_or_gt 0 a.im with ha | ha
  · rw [abs_of_nonneg ha] at hi
    have ha' : 0 < a.im := hH.trans_lt hi
    apply mul_pos _ ha'
    linarith only [hlo,mul_lt_mul_of_pos_left hi hS]
  · rw [abs_of_neg ha] at hi
    apply mul_pos_of_neg_of_neg _ ha
    linarith only [hhi,mul_lt_mul_of_pos_left hi hS]

#print axioms fourier_two_error_margin
#print axioms fourier_sign_of_error_budgets
end OpenMathResearch.LongCycleExcedances
