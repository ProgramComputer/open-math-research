import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- With v the square root of the size and z the square root of the cutoff
fraction, normalize the binomial error before multiplying by the reciprocal
old-coefficient estimate. The two factors keep the same z. -/
private theorem low_aspect_increment_cost {v z p q c e U V T w : ℝ}
    (hw : 0 < w) (hv : w ≤ v) (hV : v ≤ 100) (hz : 0 < z) (hZ : z ≤ U) (hsq : z^2 ≤ V)
    (hT : (57/100)/z ≤ T) (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hpv : p ≤ c*v) (hqv : q ≤ (7/20)*v+e) :
    (p/(v^2+1)+(57/100)/(z*v)+1/1000000)*(1+(8/3)*z^2*q) ≤
      (c+T+1/10000)/w +
        (8/3)*((c+1/10000)*V+(57/100)*U)*(7/20+e/w) := by
  have hpos : 0 < v := hw.trans_le hv
  let A := c+(57/100)/z+1/10000
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have amax : A ≤ c+T+1/10000 := by dsimp only [A]; linarith only [hT]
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
  have mass : A*z^2 ≤ (c+1/10000)*V+(57/100)*U := by
    have eq : A*z^2=(c+1/10000)*z^2+(57/100)*z := by
      dsimp only [A]
      field_simp
      ring
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ c+1/10000 by positivity),hZ]
  have vbase : A/v ≤ (c+T+1/10000)/w :=
    (div_le_div_of_nonneg_left hA hw hv).trans
      (div_le_div_of_nonneg_right amax hw.le)
  have qfrac : q/v ≤ 7/20+e/w := calc
    _ ≤ ((7/20)*v+e)/v := div_le_div_of_nonneg_right hqv hpos.le
    _ = 7/20+e/v := by field_simp
    _ ≤ _ := by linarith only [div_le_div_of_nonneg_left he hw hv]
  have mixed := mul_le_mul mass qfrac (div_nonneg hq hpos.le)
    (show 0 ≤ (c+1/10000)*V+(57/100)*U by positivity)
  calc
    _ ≤ (A/v)*(1+(8/3)*z^2*q) := mul_le_mul_of_nonneg_right cost (by positivity)
    _ = A/v+(8/3)*((A*z^2)*(q/v)) := by ring
    _ ≤ _ := by linarith only [vbase,mixed]

/-- At the lower central rank the signed step needs a sharper estimate than
at arbitrary nearby ranks. Both budgets keep the same coefficient lower bound. -/
theorem low_aspect_increment_budgets_of_size (sharp : Bool) {v z p q : ℝ}
    (hv : (if sharp then 57 else 31) ≤ v) (hV : v ≤ 100) (hz : 1/2 ≤ z)
    (hsq : z^2 ≤ 1/2) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpv : p ≤ v/2)
    (hqv : q ≤ 7/20*v+1) :
    let B := p/(v^2+1)+(57/100)/(z*v)+1/1000000
    let D := 1+(8/3)*z^2*q
    B*D < (if sharp then 67/100 else 72/100)*(99/100) ∧
      (p ≤ 7/20*v → q ≤ 7/20*v → B*D < (if sharp then 57/100 else 59/100)*(99/100)) := by
  have hz0 : 0 < z := by linarith only [hz]
  by_cases low : z ≤ 7/10
  · have zz : z^2 ≤ (49/100:ℝ) := by
      nlinarith only [pow_le_pow_left₀ hz0.le low 2]
    have t : (57/100)/z ≤ 114/100 := (div_le_iff₀ hz0).mpr (by linarith only [hz])
    have near := low_aspect_increment_cost (by cases sharp <;> norm_num) hv hV hz0 low zz t (by norm_num) (by norm_num)
      hp hq (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1) (by linarith only [hpv]) hqv
    constructor
    · cases sharp <;> norm_num at near ⊢ <;> linarith only [near]
    · intro a b
      have center := low_aspect_increment_cost (by cases sharp <;> norm_num) hv hV hz0 low zz t (by norm_num) (by norm_num)
        hp hq (by norm_num : (0:ℝ) ≤ 7/20) (by norm_num : (0:ℝ) ≤ 0) a (by linarith only [b])
      cases sharp <;> norm_num at center ⊢ <;> linarith only [center]
  · have z' : z ≤ 70711/100000 := le_of_sq_le_sq (by linarith only [hsq]) (by norm_num)
    have t : (57/100)/z ≤ 57/70 := (div_le_iff₀ hz0).mpr (by linarith only [lt_of_not_ge low])
    have near := low_aspect_increment_cost (by cases sharp <;> norm_num) hv hV hz0 z' hsq t (by norm_num) (by norm_num)
      hp hq (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1) (by linarith only [hpv]) hqv
    constructor
    · cases sharp <;> norm_num at near ⊢ <;> linarith only [near]
    · intro a b
      have center := low_aspect_increment_cost (by cases sharp <;> norm_num) hv hV hz0 z' hsq t (by norm_num) (by norm_num)
        hp hq (by norm_num : (0:ℝ) ≤ 7/20) (by norm_num : (0:ℝ) ≤ 0) a (by linarith only [b])
      cases sharp <;> norm_num at center ⊢ <;> linarith only [center]

theorem low_aspect_increment_budgets {v z p q : ℝ}
    (hv : 57 ≤ v) (hV : v ≤ 100) (hz : 1/2 ≤ z)
    (hsq : z^2 ≤ 1/2) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpv : p ≤ v/2)
    (hqv : q ≤ 7/20*v+1) :
    let B := p/(v^2+1)+(57/100)/(z*v)+1/1000000
    let D := 1+(8/3)*z^2*q
    B*D < (67/100)*(99/100) ∧
      (p ≤ 7/20*v → q ≤ 7/20*v → B*D < (57/100)*(99/100)) :=
  low_aspect_increment_budgets_of_size true hv hV hz hsq hp hq hpv hqv

#print axioms low_aspect_increment_budgets_of_size
#print axioms low_aspect_increment_budgets
end OpenMathResearch.LongCycleExcedances
