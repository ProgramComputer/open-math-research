import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- With v the square root of the size and z the square root of the cutoff
fraction, normalize the binomial error before multiplying by the reciprocal
old-coefficient estimate. This retains the common z in the two factors. -/
private theorem low_aspect_increment_cost {v z p q c e : ℝ}
    (hv : 77 ≤ v) (hV : v ≤ 100) (hz : 1/2 ≤ z) (hZ : z ≤ 71/100)
    (hsq : z^2 ≤ 1/2) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hpv : p ≤ c*v) (hqv : q ≤ (7/20)*v+e) :
    (p/(v^2+1)+(57/100)/(z*v)+1/1000000)*(1+(8/3)*z^2*q) ≤
      (c+11401/10000)/77 +
        (8/3)*((c+1/10000)/2+(57/100)*(71/100))*(7/20+e/77) := by
  have hpos : 0 < v := by linarith only [hv]
  have zpos : 0 < z := by linarith only [hz]
  let A := c+(57/100)/z+1/10000
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have zterm : (57/100)/z ≤ 114/100 := (div_le_iff₀ zpos).mpr (by linarith only [hz])
  have amax : A ≤ c+11401/10000 := by dsimp only [A]; linarith only [zterm]
  have front : p/(v^2+1) ≤ c/v := calc
    _ ≤ p/v^2 := div_le_div_of_nonneg_left hp (by positivity) (by linarith)
    _ ≤ (c*v)/v^2 := div_le_div_of_nonneg_right hpv (by positivity)
    _ = _ := by field_simp
  have eps : (1/1000000:ℝ) ≤ (1/10000)/v := (le_div_iff₀ hpos).mpr (by linarith only [hV])
  have cost : p/(v^2+1)+(57/100)/(z*v)+1/1000000 ≤ A/v := by
    rw [←div_div]
    dsimp only [A]
    rw [add_div,add_div]
    linarith only [front,eps]
  have mass : A*z^2 ≤ (c+1/10000)/2+(57/100)*(71/100) := by
    have eq : A*z^2=(c+1/10000)*z^2+(57/100)*z := by
      dsimp only [A]
      field_simp
      ring
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ c+1/10000 by positivity),hZ]
  have vbase : A/v ≤ (c+11401/10000)/77 :=
    (div_le_div_of_nonneg_left hA (by norm_num) hv).trans
      (div_le_div_of_nonneg_right amax (by norm_num))
  have qfrac : q/v ≤ 7/20+e/77 := calc
    _ ≤ ((7/20)*v+e)/v := div_le_div_of_nonneg_right hqv hpos.le
    _ = 7/20+e/v := by field_simp
    _ ≤ _ := by linarith only [div_le_div_of_nonneg_left he (by norm_num : (0:ℝ) < 77) hv]
  have mixed := mul_le_mul mass qfrac (div_nonneg hq hpos.le)
    (show 0 ≤ (c+1/10000)/2+(57/100)*(71/100) by positivity)
  calc
    _ ≤ (A/v)*(1+(8/3)*z^2*q) := mul_le_mul_of_nonneg_right cost (by positivity)
    _ = A/v+(8/3)*((A*z^2)*(q/v)) := by ring
    _ ≤ _ := by linarith only [vbase,mixed]

/-- At the lower central rank the signed step needs a sharper estimate than
at arbitrary nearby ranks. Both budgets keep the same coefficient lower bound. -/
theorem low_aspect_increment_budgets {v z p q : ℝ}
    (hv : 77 ≤ v) (hV : v ≤ 100) (hz : 1/2 ≤ z) (hZ : z ≤ 71/100)
    (hsq : z^2 ≤ 1/2) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpv : p ≤ v/2)
    (hqv : q ≤ 7/20*v+1) :
    let B := p/(v^2+1)+(57/100)/(z*v)+1/1000000
    let D := 1+(8/3)*z^2*q
    B*D < (67/100)*(99/100) ∧
      (p ≤ 7/20*v → q ≤ 7/20*v → B*D < (57/100)*(99/100)) := by
  have near := low_aspect_increment_cost (c:=1/2) (e:=1) hv hV hz hZ hsq hp hq
    (by norm_num) (by norm_num) (by linarith only [hpv]) hqv
  constructor
  · linarith only [near]
  · intro hpc hqc
    have center := low_aspect_increment_cost (c:=7/20) (e:=0) hv hV hz hZ hsq hp hq
      (by norm_num) (by norm_num) hpc (by linarith only [hqc])
    linarith only [center]

#print axioms low_aspect_increment_budgets
end OpenMathResearch.LongCycleExcedances
