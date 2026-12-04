import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real

/-- Project the original centered Fourier row errors onto the unshifted
sine determinant. The principal contribution is the cosine of the phase shift. -/
theorem positive_sine_projection {x phi y z b₀ b₁ : ℝ}
    (h₀ : |y-cos phi| ≤ b₀) (h₁ : |z+sin phi| ≤ b₁)
    (hc : 0 < cos (x-phi)) (hb : b₀^2+b₁^2 < cos (x-phi)^2) :
    0 < cos x*y - sin x*z := by
  let e := y-cos phi
  let d := z+sin phi
  have he : e^2 ≤ b₀^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg e) h₀ 2
  have hd : d^2 ≤ b₁^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) h₁ 2
  have rot : (cos x*e-sin x*d)^2+(sin x*e+cos x*d)^2=e^2+d^2 := calc
    _ = (sin x^2+cos x^2)*(e^2+d^2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq,one_mul]
  have proj : (cos x*e-sin x*d)^2 < cos (x-phi)^2 := by
    linarith only [rot,sq_nonneg (sin x*e+cos x*d),he,hd,hb]
  have low : -cos (x-phi) < cos x*e-sin x*d := by
    by_contra! hn
    have hneg : cos (x-phi) ≤ -(cos x*e-sin x*d) := by linarith only [hn]
    have h := pow_le_pow_left₀ hc.le hneg 2
    rw [neg_sq] at h
    exact (not_le_of_gt proj) h
  dsimp only [e,d] at low
  rw [cos_sub] at low
  linarith only [low]

/-- Remove the common positive normalization of the two consecutive rows
and convert their centered difference back to the sine determinant. -/
theorem positive_raw_sine_determinant {x θ p q Y Z scale : ℝ}
    (hs : 0 < sin θ) (hr : 0 < scale)
    (hy : scale*p=Y) (hz : scale*q=cos θ*Y+sin θ*Z)
    (h : 0 < cos x*Y-sin x*Z) : 0 < sin (x+θ)*p-sin x*q := by
  have eqn : scale*(sin (x+θ)*p-sin x*q)=sin θ*(cos x*Y-sin x*Z) := by
    rw [sin_add]
    linear_combination (sin x*cos θ+cos x*sin θ)*hy-sin x*hz
  exact pos_of_mul_pos_right (eqn.trans_gt (mul_pos hs h)) hr.le

#print axioms positive_sine_projection
#print axioms positive_raw_sine_determinant
end RepositoryQuotientAudit
