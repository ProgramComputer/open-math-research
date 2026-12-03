import LowerAspect13Harmonic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

private def headSum (m : ℕ) (u : ℂ) : ℂ :=
  ∑ j ∈ range (m+1), u^(j+2)/((j+2:ℕ):ℂ)

private theorem headSum_abel (u : ℂ) (hu : ‖u‖=1) (m : ℕ) :
    ‖(1-u)*headSum m u+u^(m+3)/((m:ℂ)+2)‖ ≤ 1-1/((m:ℝ)+2) := by
  induction m with
  | zero =>
    have e : (1-u)*headSum 0 u+u^(0+3)/((0:ℂ)+2) = u^2/2 := by
      simp [headSum]
      ring
    simp only [Nat.cast_zero]
    rw [e,norm_div,norm_pow,hu]
    norm_num
  | succ m ih =>
    have h₂ : (m:ℝ)+2 > 0 := by positivity
    have h₃ : (m:ℝ)+3 > 0 := by positivity
    let d := 1/((m:ℝ)+3) - 1/((m:ℝ)+2)
    have hd : d ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le h₂ (by linarith))
    have next : headSum (m+1) u = headSum m u + u^(m+3)/((m:ℂ)+3) := by
      unfold headSum
      rw [sum_range_succ]
      push_cast
      ring
    have step : (1-u)*headSum (m+1) u+u^(m+1+3)/(((m+1:ℕ):ℂ)+2) =
        ((1-u)*headSum m u+u^(m+3)/((m:ℂ)+2)) + (d:ℂ)*u^(m+3) := by
      rw [next,show m+1+3=m+3+1 by omega,pow_succ]
      dsimp [d]
      push_cast
      ring
    rw [step]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hd]
    push_cast
    dsimp [d]
    rw [show (m:ℝ)+1+2=(m:ℝ)+3 by ring]
    linarith only [ih]

/-- Abel summation bounds a unit-circle harmonic tail by the reciprocal
of its distance from one, uniformly in the cutoff. -/
theorem principalHarmonic_gap {k : ℕ} (u : ℂ) (hu : ‖u‖=1) :
    ‖1-u‖ * ‖principalHarmonic k u‖ ≤ 1 := by
  by_cases h : k ≤ 2
  · simp [principalHarmonic,Nat.sub_eq_zero_of_le h]
  let m := k-3
  have hm : k-2=m+1 := by dsimp [m]; omega
  have hh : principalHarmonic k u = headSum m u := by simp only [principalHarmonic,headSum,hm]
  rw [hh,←norm_mul]
  let a := (1-u)*headSum m u
  let b := u^(m+3)/((m:ℂ)+2)
  have ht : ‖a‖ ≤ ‖a+b‖+‖b‖ := by simpa only [add_sub_cancel_right] using norm_sub_le (a+b) b
  have hnorm : ‖b‖=1/((m:ℝ)+2) := by
    have cast : (m:ℂ)+2 = (((m:ℝ)+2:ℝ):ℂ) := by push_cast; rfl
    dsimp [b]
    rw [norm_div,norm_pow,hu,one_pow,cast,Complex.norm_of_nonneg (by positivity)]
  have hab := headSum_abel u hu m
  change ‖a+b‖ ≤ _ at hab
  change ‖a‖ ≤ 1
  linarith only [ht,hnorm,hab]

#print axioms log_one_sub_re_add_le
#print axioms principalHarmonic_gap
end OpenMathResearch.LongCycleExcedances
