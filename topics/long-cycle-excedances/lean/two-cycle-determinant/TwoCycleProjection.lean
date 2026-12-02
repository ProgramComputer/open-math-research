import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- Exact sine projection for the same odd pole in two neighboring degrees.
The offset is the old phase, independently of the degree of the companion. -/
theorem two_cycle_project_pole {θ α p : ℝ} (hS : sin θ ≠ 0) {w : ℂ}
    (hw : w = (cos θ:ℂ) + Complex.I*(p:ℂ)*(sin θ:ℂ)) (hw₀ : w ≠ 0) (m : ℕ) :
    ((sin (α+θ):ℂ)*w⁻¹^m - (sin α:ℂ)*w⁻¹^(m+1))/(sin θ:ℂ) =
      w⁻¹^(m+1)*((cos (α+θ):ℂ)+Complex.I*(p:ℂ)*(sin (α+θ):ℂ)) := by
  have htr : sin α = sin (α+θ)*cos θ - cos (α+θ)*sin θ := by
    rw [←sin_sub,add_sub_cancel_right]
  have he : (sin α:ℂ) = (sin (α+θ):ℂ)*(cos θ:ℂ)-(cos (α+θ):ℂ)*(sin θ:ℂ) := by
    exact_mod_cast htr
  have hC : (sin θ:ℂ) ≠ 0 := by exact_mod_cast hS
  apply (div_eq_iff hC).mpr
  rw [he,pow_succ]
  have hc : w*w⁻¹ = 1 := mul_inv_cancel₀ hw₀
  calc
    _ = w⁻¹^m*w⁻¹*((sin (α+θ):ℂ)*w -
        ((sin (α+θ):ℂ)*(cos θ:ℂ)-(cos (α+θ):ℂ)*(sin θ:ℂ))) := by
      linear_combination -(sin (α+θ):ℂ)*w⁻¹^m*hc
    _ = _ := by rw [hw]; ring

/-- A minor odd pole contributes at most its absolute index times the next
radial power, with no division by a small sine left in the estimate. -/
theorem two_cycle_project_norm {θ α p : ℝ} (hS : sin θ ≠ 0) (hp : 1 ≤ |p|) {w : ℂ}
    (hw : w = (cos θ:ℂ) + Complex.I*(p:ℂ)*(sin θ:ℂ)) (hw₀ : w ≠ 0) (m : ℕ) :
    ‖((sin (α+θ):ℂ)*w⁻¹^m - (sin α:ℂ)*w⁻¹^(m+1))/(sin θ:ℂ)‖ ≤
      ‖w⁻¹‖^(m+1)*|p| := by
  rw [two_cycle_project_pole hS hw hw₀,norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,sq_abs]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  have hp₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hp 2
  rw [one_pow,sq_abs] at hp₂
  have trig := Real.sin_sq_add_cos_sq (α+θ)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp₂) (sq_nonneg (cos (α+θ))),trig,
    congrArg (fun a : ℝ => p^2*a) trig]

#print axioms two_cycle_project_pole
#print axioms two_cycle_project_norm
end OpenMathResearch.LongCycleExcedances
