import OccupationSignedPrimitive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Set

private theorem arctan_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    x-x^3/3 ≤ arctan x := by
  let F (y : ℝ) := arctan y-(y-y^3/3)
  have hF (y : ℝ) : HasDerivAt F (y^4/(1+y^2)) y := by
    have hPow : HasDerivAt (fun t : ℝ => t^3/3) (3*y^2/3) y := by
      simpa using ((hasDerivAt_id y).pow 3).div_const (3:ℝ)
    have hrate : 1/(1+y^2) - (1-3*y^2/3) = y^4/(1+y^2) := by
      have hy : (1+y^2:ℝ) ≠ 0 := by positivity
      field_simp [hy]
      ring
    rw [← hrate]
    exact (hasDerivAt_arctan y).sub ((hasDerivAt_id y).sub hPow)
  have hmono : MonotoneOn F (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact (fun y _ => (hF y).continuousAt.continuousWithinAt)
    · exact (fun y _ => (hF y).differentiableAt.differentiableWithinAt)
    · intro y _
      rw [(hF y).deriv]
      positivity
  have hh := hmono (show 0 ∈ Icc 0 x from ⟨le_rfl,hx⟩)
    (show x ∈ Icc 0 x from ⟨hx,le_rfl⟩) hx
  simpa [F,sub_nonneg] using hh

private theorem arctan_mul_tan_le_mul {p θ : ℝ} (hp : 1 ≤ p) (hθ : 0 ≤ θ)
    (hθ' : θ < π/2) : arctan (p*tan θ) ≤ p*θ := by
  let F (x : ℝ) := p*x-arctan (p*tan x)
  have hF (x : ℝ) (hx : x ∈ Icc 0 θ) :
      HasDerivAt F (p-p/(cos x^2+p^2*sin x^2)) x := by
    have hc : 0 < cos x := cos_pos_of_mem_Ioo
      ⟨by linarith only [hx.1, pi_pos], hx.2.trans_lt hθ'⟩
    have hd : HasDerivAt (fun y => arctan (p*tan y))
        (p/(cos x^2+p^2*sin x^2)) x := by
      have hrate : (1/(1+(p*tan x)^2))*(p*(1/cos x^2)) = p/(cos x^2+p^2*sin x^2) := by
        rw [tan_eq_sin_div_cos]
        have hden : (cos x^2+p^2*sin x^2) ≠ 0 := by positivity
        field_simp [hc.ne',hden]
      rw [← hrate]
      exact (hasDerivAt_arctan (p*tan x)).comp x ((hasDerivAt_tan hc.ne').const_mul p)
    exact (hasDerivAt_const_mul (x:=x) p).fun_sub hd
  have hmono : MonotoneOn F (Icc 0 θ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
    · exact (fun x hx => (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [(hF x (interior_subset hx)).deriv]
      have hp2 : 1 ≤ p^2 := by nlinarith only [sq_nonneg (p-1), hp]
      have hden : 1 ≤ cos x^2+p^2*sin x^2 := by
        nlinarith only [sin_sq_add_cos_sq x, mul_nonneg (sub_nonneg.mpr hp2) (sq_nonneg (sin x))]
      exact sub_nonneg.mpr ((div_le_iff₀ (by linarith only [hden])).2
        (by nlinarith only [mul_nonneg (show 0 ≤ p by linarith only [hp]) (sub_nonneg.mpr hden)]))
  have hh := hmono (show 0 ∈ Icc 0 θ from ⟨le_rfl,hθ⟩)
    (show θ ∈ Icc 0 θ from ⟨hθ,le_rfl⟩) hθ
  simpa [F,sub_nonneg] using hh

/-- The principal argument of the actual pole on the first quadrant has
the arctangent expression with the same signed pole index. -/
theorem paired_pole_arg_eq_arctan (q : ℤ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < π/2) :
    Complex.arg (pairedPoleDenom (cos θ) (sin θ) q) = arctan ((2*(q:ℝ)+1)*tan θ) := by
  let w := pairedPoleDenom (cos θ) (sin θ) q
  have hre : w.re = cos θ := by
    simp [w, pairedPoleDenom, Complex.add_re, Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos]
  have him : w.im = (2*(q:ℝ)+1)*sin θ := by
    simp [w, pairedPoleDenom, Complex.add_im, Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin]
  have hc : 0 < w.re := by
    rw [hre]
    exact cos_pos_of_mem_Ioo ⟨by linarith only [hθ,pi_pos],hθ'⟩
  have hlo := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hc)
  have hhi := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hc)
  change Complex.arg w = _
  rw [← arctan_tan hlo hhi, Complex.tan_arg, hre, him, tan_eq_sin_div_cos, mul_div_assoc]

/-- The two unit-modulus pole indices admit the exact absolute phase. -/
theorem paired_pole_abs_arg_eq_of_modulus_one (q : ℤ) (hq : |2*(q:ℝ)+1|=1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < π/2) :
    |Complex.arg (pairedPoleDenom (cos θ) (sin θ) q)| = θ := by
  rw [paired_pole_arg_eq_arctan q hθ hθ']
  have hp : -(π/2) < θ := by linarith only [hθ,pi_pos]
  by_cases h : 0 ≤ 2*(q:ℝ)+1
  · rw [abs_of_nonneg h] at hq
    rw [hq,one_mul,arctan_tan hp hθ',abs_of_nonneg hθ]
  · rw [abs_of_neg (lt_of_not_ge h)] at hq
    have he : 2*(q:ℝ)+1 = -1 := by linarith only [hq]
    rw [he,neg_one_mul,arctan_neg,arctan_tan hp hθ',abs_neg,abs_of_nonneg hθ]

/-- At the reflected principal pole the signed phase has no cubic error. -/
theorem centered_principal_phase_reflected (j : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < π/2) :
    centeredPrincipalPhase j θ (-1) = (2*(j:ℝ)+1)*θ := by
  unfold centeredPrincipalPhase
  rw [if_neg (by decide : ¬ ((0:ℤ) < -1)),
    paired_pole_abs_arg_eq_of_modulus_one (-1) (by norm_num) hθ hθ']
  push_cast
  ring

/-- The branch-independent absolute phase bounds used in the signed
singleton comparison. They apply to either half of the actual lattice. -/
theorem paired_pole_abs_arg_bounds (q : ℤ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < π/2) :
    let p := |2*(q:ℝ)+1|
    let φ := |Complex.arg (pairedPoleDenom (cos θ) (sin θ) q)|
    p*θ-(p*θ)^3/3 ≤ φ ∧ φ ≤ p*θ := by
  let p := |2*(q:ℝ)+1|
  have ht : 0 ≤ tan θ := hθ.trans (le_tan hθ hθ')
  have harg : |Complex.arg (pairedPoleDenom (cos θ) (sin θ) q)| = arctan (p*tan θ) := by
    rw [paired_pole_arg_eq_arctan q hθ hθ']
    by_cases hq : 0 ≤ (2*(q:ℝ)+1)
    · rw [abs_of_nonneg (arctan_nonneg.mpr (mul_nonneg hq ht))]
      simp [p, abs_of_nonneg hq]
    · have hq' : 2*(q:ℝ)+1 ≤ 0 := (lt_of_not_ge hq).le
      rw [abs_of_nonpos (arctan_le_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hq' ht))]
      simp only [p, abs_of_nonpos hq', neg_mul, arctan_neg]
  have hp : (1:ℝ) ≤ p := by
    change (1:ℝ) ≤ |2*(q:ℝ)+1|
    have hz : (1:ℤ) ≤ |2*q+1| := by
      have hn : (2*q+1:ℤ) ≠ 0 := by omega
      exact Int.add_one_le_iff.mpr (abs_pos.mpr hn)
    exact_mod_cast hz
  change p*θ-(p*θ)^3/3 ≤ _ ∧ _ ≤ p*θ
  rw [harg]
  exact ⟨(arctan_ge_cubic (mul_nonneg (by positivity) hθ)).trans
    (arctan_le_arctan_iff.mpr (mul_le_mul_of_nonneg_left (le_tan hθ hθ') (by positivity))),
    arctan_mul_tan_le_mul hp hθ hθ'⟩

/-- A single pair of bounds for the signed phase at either positive or
negative companion poles. Its leading slope is the actual pole gap. -/
theorem centered_principal_phase_bounds (j : ℕ) {q : ℤ} (hq : q ≠ 0)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < π/2) :
    let p := |2*(q:ℝ)+1|
    let slope := 2 * |(q:ℝ)| * ((j+1:ℕ):ℝ) - p
    slope*θ-(j:ℝ)*(p*θ)^3/3 ≤ centeredPrincipalPhase j θ q ∧
      centeredPrincipalPhase j θ q ≤ slope*θ := by
  let p := |2*(q:ℝ)+1|
  let w := pairedPoleDenom (cos θ) (sin θ) q
  let s : ℝ := ((j+1:ℕ):ℝ)
  let c := if 0<q then -(s*θ) else s*θ
  have hphase : centeredPrincipalPhase j θ q = (j:ℝ) * |Complex.arg w| + c := by
    by_cases h : 0 < q
    · have hqR : (0:ℝ) < q := by exact_mod_cast h
      have ha : 0 ≤ Complex.arg w := by
        dsimp only [w]
        rw [paired_pole_arg_eq_arctan q hθ hθ']
        exact arctan_nonneg.mpr (mul_nonneg (by positivity) (hθ.trans (le_tan hθ hθ')))
      simp [centeredPrincipalPhase,w,c,s,h,abs_of_nonneg ha,sub_eq_add_neg]
    · simp [centeredPrincipalPhase,w,c,s,h]
  have hbase : (2 * |(q:ℝ)| * s-p)*θ = (j:ℝ)*p*θ+c := by
    by_cases h : 0 < q
    · have hqR : (0:ℝ)<q := by exact_mod_cast h
      have hp : 0≤2*(q:ℝ)+1 := by positivity
      simp only [c,h,if_pos,p,abs_of_nonneg hp,abs_of_pos hqR,s]
      push_cast
      ring
    · have hn : q<0 := by omega
      have hnR : (q:ℝ)<0 := by exact_mod_cast hn
      have hp : (2*(q:ℝ)+1) < 0 := by exact_mod_cast (show 2*q+1<0 by omega)
      simp only [c,if_neg h,p,abs_of_neg hp,abs_of_neg hnR,s]
      push_cast
      ring
  obtain ⟨hl,hu⟩ := paired_pole_abs_arg_bounds q hθ hθ'
  change (2 * |(q:ℝ)| * s-p)*θ-(j:ℝ)*(p*θ)^3/3 ≤ _ ∧
    _ ≤ (2 * |(q:ℝ)| * s-p)*θ
  rw [hphase,hbase]
  constructor
  · have H := add_le_add_right (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) j)) c
    convert H using 1 <;> first | rfl | ring
  · have H := add_le_add_right (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) j)) c
    convert H using 1 <;> first | rfl | ring

/-- An upper bound for the sine on an interval stated in units of pi.
Only periods meeting the interval can contribute a positive sine. -/
theorem signed_sine_interval_le {x lo hi cap : ℝ} (hl : lo ≤ x) (hh : x ≤ hi)
    (hn : 0 ≤ cap) (hc : ∀ m : ℤ, ⌊lo/2⌋ ≤ m → m ≤ ⌊hi/2⌋ →
      π * min (hi-2*(m:ℝ)) (2*(m:ℝ)+1-lo) ≤ cap) : sin (π*x) ≤ min 1 cap := by
  let m : ℤ := ⌊x/2⌋
  let r := x-2*(m:ℝ)
  have h0 : 0 ≤ r := by
    have h := Int.floor_le (x/2)
    dsimp [r,m]
    linarith only [h]
  have h2 : r < 2 := by
    have h := Int.lt_floor_add_one (x/2)
    dsimp [r,m]
    linarith only [h]
  have hperiod : sin (π*x) = sin (π*r) := by
    rw [show π*r=π*x-(m:ℝ)*(2*π) by dsimp [r]; ring, sin_sub_int_mul_two_pi]
  refine le_min (sin_le_one _) ?_
  rw [hperiod]
  by_cases hr : r ≤ 1
  · apply le_trans _ (hc m (Int.floor_mono (by linarith only [hl])) (Int.floor_mono (by linarith only [hh])))
    rw [mul_min_of_nonneg _ _ pi_pos.le]
    apply le_min
    · exact (sin_le (mul_nonneg pi_pos.le h0)).trans
        (mul_le_mul_of_nonneg_left (by dsimp only [r]; linarith only [hh]) pi_pos.le)
    · have hx : 0 ≤ π-π*r := by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hr)]
      calc
        _ = sin (π-π*r) := (sin_pi_sub _).symm
        _ ≤ π-π*r := sin_le hx
        _ ≤ π*(2*(m:ℝ)+1-lo) := by
          dsimp only [r]
          nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hl)]
  · have hs : 0 ≤ sin (π*(r-1)) := sin_nonneg_of_mem_Icc
      ⟨mul_nonneg pi_pos.le (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hr))),
       by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr h2.le)]⟩
    rw [show π*r = π*(r-1)+π by ring, sin_add_pi]
    exact (neg_nonpos.mpr hs).trans hn

/-- At regular degrees, adding one unit of pi reverses the sine sign. -/
def centeredPrincipalSineArgument (k j : ℕ) (θ : ℝ) (q : ℤ) : ℝ :=
  centeredPrincipalPhase j θ q/π + (if j+1=k then 0 else 1)

theorem centered_principal_signed_sine_eq (k j : ℕ) (θ : ℝ) (q : ℤ) :
    centeredPrincipalSignedSine k j θ q = sin (π*centeredPrincipalSineArgument k j θ q) := by
  have hcancel : π*(centeredPrincipalPhase j θ q/π)=centeredPrincipalPhase j θ q := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ pi_ne_zero]
  by_cases hs : j+1=k
  · simp only [centeredPrincipalSignedSine,centeredPrincipalSineArgument,if_pos hs,add_zero,hcancel]
  · simp only [centeredPrincipalSignedSine,centeredPrincipalSineArgument,if_neg hs,
      mul_add,mul_one,hcancel,sin_add_pi]

/-- A checked interval for the normalized argument supplies the signed
cap needed by the actual singleton comparison. -/
theorem centered_principal_signed_sine_interval_le {k j : ℕ} {θ : ℝ} {q : ℤ}
    {lo hi cap : ℝ} (hl : lo ≤ centeredPrincipalSineArgument k j θ q)
    (hh : centeredPrincipalSineArgument k j θ q ≤ hi) (hn : 0 ≤ cap)
    (hc : ∀ m : ℤ, ⌊lo/2⌋ ≤ m → m ≤ ⌊hi/2⌋ →
      π * min (hi-2*(m:ℝ)) (2*(m:ℝ)+1-lo) ≤ cap) :
    centeredPrincipalSignedSine k j θ q ≤ min 1 cap := by
  rw [centered_principal_signed_sine_eq]
  exact signed_sine_interval_le hl hh hn hc

#print axioms paired_pole_arg_eq_arctan
#print axioms paired_pole_abs_arg_bounds
#print axioms centered_principal_phase_reflected
#print axioms centered_principal_phase_bounds
#print axioms signed_sine_interval_le
#print axioms centered_principal_signed_sine_interval_le
end OpenMathResearch.LongCycleExcedances
