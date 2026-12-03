import FourierSineProjection
import RepositoryFourErrorDeterminant

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles LongCycleBounds OpenMathResearch.LongCycleExcedances

/-- Normalization from the residue computation differs from the angular
original row by one positive factor independent of the row degree. -/
theorem fourier_row_angular_scale (m k : ℕ) {θ U : ℝ} (hU : 0 < U) :
    let r := π/sin θ
    let s := r*cos θ
    let v := 1+exp (-s)
    r/(2*U*v)*angularOriginalRow k m θ =
      r^(m+1)/(2*U)*((enumerator m k).eval (-exp (-s))/(v^(m+1)*m.factorial)) := by
  intro r s v
  have hv : 0 < v := by dsimp only [v]; positivity
  have hf : (m.factorial:ℝ) ≠ 0 := by positivity
  unfold angularOriginalRow Band.normalizedEnumerator
  change r/(2*U*v)*(r^m*((enumerator m k).eval (-exp (-s))/(1- -exp (-s))^m)/(m.factorial:ℝ)) = _
  rw [sub_neg_eq_add]
  change r/(2*U*v)*(r^m*((enumerator m k).eval (-exp (-s))/v^m)/(m.factorial:ℝ)) = _
  rw [pow_succ,pow_succ]
  field_simp [hU.ne',hv.ne',hf]

/-- A joint error strictly below the squared cosine of the phase shift gives
positive sine determinant of the two original consecutive enumerators. -/
theorem original_determinant_of_centered_errors {k n : ℕ} {θ U phi b₀ b₁ : ℝ}
    (hk : 0 < k) (hs : 0 < sin θ) (hU : 0 < U) :
    let r := π/sin θ
    let s := r*cos θ
    let Y := fun m : ℕ => r^(m+1)/(2*U) *
      ((enumerator m k).eval (-exp (-s))/((1+exp (-s))^(m+1)*m.factorial))
    |Y n-cos phi| ≤ b₀ →
    |(Y (n+1)-cos θ*Y n)/sin θ+sin phi| ≤ b₁ →
    0 < cos ((n:ℝ)*θ-phi) →
    b₀^2+b₁^2 < cos ((n:ℝ)*θ-phi)^2 →
    0 < scaledOriginalDeterminant k n θ := by
  intro r s Y ho hn hc hb
  let Z := (Y (n+1)-cos θ*Y n)/sin θ
  have proj := positive_sine_projection ho hn hc hb
  let scale := r/(2*U*(1+exp (-s)))
  have hscale : 0 < scale := by dsimp only [scale,r]; positivity
  have hscaled (m : ℕ) : scale*angularOriginalRow k m θ=Y m :=
    fourier_row_angular_scale m k hU
  have hz : scale*angularOriginalRow k (n+1) θ = cos θ*Y n + sin θ*Z := by
    rw [hscaled]
    dsimp only [Z]
    field_simp [hs.ne']
    ring
  have pos := positive_raw_sine_determinant hs hscale (hscaled n) hz proj
  exact mul_pos (div_pos (Nat.cast_pos.mpr hk) hs) pos

#print axioms fourier_row_angular_scale
#print axioms original_determinant_of_centered_errors
end RepositoryQuotientAudit
