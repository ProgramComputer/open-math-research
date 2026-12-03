import AngularRootSelection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances
open Real

private theorem nonneg_of_nonneg_deriv (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hz : f 0=0)
    (h : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv f x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuous.continuousOn hf.differentiableOn
    (fun _ he => h _ (interior_subset he))
  simpa only [hz] using hm (show (0:ℝ) ∈ Set.Ici 0 by simp) (Set.mem_Ici.mpr hx) hx

/-- Four integrations of the cubic sine bound give the degree-seven lower polynomial. -/
theorem occupation_sine_seventh {x : ℝ} (hx : 0 ≤ x) :
    x-x^3/6+x^5/120-x^7/5040 ≤ sin x := by
  let f₃ (t : ℝ) := -cos t+1-t^2/2+t^4/24
  let f₂ (t : ℝ) := -sin t+t-t^3/6+t^5/120
  let f₁ (t : ℝ) := cos t-1+t^2/2-t^4/24+t^6/720
  let f₀ (t : ℝ) := sin t-(t-t^3/6+t^5/120-t^7/5040)
  have h₃ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f₃ t := by
    apply nonneg_of_nonneg_deriv f₃ (by dsimp [f₃]; fun_prop) (by simp [f₃]) _ ht
    intro y hy
    have hd : deriv f₃ y = sin y-y+y^3/6 := by simp (disch := fun_prop) [f₃]; ring
    rw [hd]
    linarith only [sin_ge_sub_cube hy]
  have h₂ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f₂ t := by
    apply nonneg_of_nonneg_deriv f₂ (by dsimp [f₂]; fun_prop) (by simp [f₂]) _ ht
    intro y hy
    have hd : deriv f₂ y = f₃ y := by simp (disch := fun_prop) [f₂,f₃]; ring
    exact hd.ge.trans' (h₃ y hy)
  have h₁ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f₁ t := by
    apply nonneg_of_nonneg_deriv f₁ (by dsimp [f₁]; fun_prop) (by simp [f₁]) _ ht
    intro y hy
    have hd : deriv f₁ y = f₂ y := by simp (disch := fun_prop) [f₁,f₂]; ring
    exact hd.ge.trans' (h₂ y hy)
  have h₀ : 0 ≤ f₀ x := by
    apply nonneg_of_nonneg_deriv f₀ (by dsimp [f₀]; fun_prop) (by simp [f₀]) _ hx
    intro y hy
    have hd : deriv f₀ y = f₁ y := by simp (disch := fun_prop) [f₀,f₁]; ring
    exact hd.ge.trans' (h₁ y hy)
  exact sub_nonneg.mp h₀

/-- Degree-seven lower bound for the sine at an integer phase rank.
The test is entirely in natural numbers. -/
def occupationEntranceCheck (n k rank floor : ℕ) : Bool :=
  let p := 3141592*rank
  let d := 1000000*n
  decide (5040*floor*d^7+840*k*p^3*d^4+k*p^7 ≤ 5040*k*p*d^6+42*k*p^5*d^2)

/-- Checking once at the entrance rank certifies every later rank on
the half-axis using monotonicity of the actual sine. -/
theorem occupation_entrance_sine {n k e j a : ℕ} (hn : 0 < n) (he : e ≤ j) (hj : 2*j ≤ n)
    (hc : occupationEntranceCheck n k e a=true) : (a:ℝ) ≤ (k:ℝ)*sin (integerPhaseAngle n j) := by
  let p : ℕ := 3141592*e
  let d : ℕ := 1000000*n
  let y : ℝ := (p:ℝ)/d
  have hd : (0:ℝ) < d := by dsimp only [d]; positivity
  have hnat : 5040*a*d^7+840*k*p^3*d^4+k*p^7 ≤ 5040*k*p*d^6+42*k*p^5*d^2 := of_decide_eq_true hc
  have hr : 5040*(a:ℝ)*(d:ℝ)^7+840*(k:ℝ)*(p:ℝ)^3*(d:ℝ)^4+(k:ℝ)*(p:ℝ)^7 ≤
      5040*(k:ℝ)*(p:ℝ)*(d:ℝ)^6+42*(k:ℝ)*(p:ℝ)^5*(d:ℝ)^2 := by exact_mod_cast hnat
  have hcard : (a:ℝ) ≤ (k:ℝ)*(y-y^3/6+y^5/120-y^7/5040) := by
    dsimp only [y]
    field_simp [hd.ne']
    linarith only [hr]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hpi : (3141592:ℝ)/1000000 ≤ π := by linarith only [pi_gt_d6]
  have hleft : y ≤ integerPhaseAngle n e := by
    change (((3141592*e:ℕ):ℝ)/((1000000*n:ℕ):ℝ)) ≤ (e:ℝ)*π/n
    push_cast
    rw [←div_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    linarith only [mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg (α:=ℝ) e)]
  have hθ := hleft.trans ((integerPhaseAngle_strictMono hn).monotone he)
  have hy : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hd.le
  have hu : integerPhaseAngle n j ≤ π/2 := by
    apply (div_le_iff₀ hnR).mpr
    have hcast : (2:ℝ)*(j:ℝ) ≤ n := by exact_mod_cast hj
    nlinarith only [mul_le_mul_of_nonneg_right hcast pi_pos.le]
  exact hcard.trans (mul_le_mul_of_nonneg_left ((occupation_sine_seventh hy).trans
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hy,pi_pos]) hu hθ)) (Nat.cast_nonneg _))

#print axioms occupation_sine_seventh
#print axioms occupation_entrance_sine
end OpenMathResearch.LongCycleExcedances
