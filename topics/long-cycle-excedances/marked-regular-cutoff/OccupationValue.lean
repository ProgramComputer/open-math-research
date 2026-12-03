import NonprincipalValueCost
import RegularValueCost
import OccupationResidual

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability

/-- The signed adjacent-row projection cancels the outside inverse sine
for the entire old-value term, at every signed odd pole. -/
theorem occupation_value_cap {n k t : ℕ} (d : ℕ → ℝ) {θ : ℝ} (hS : 0 < sin θ) (a : ℤ)
    {prob rad : ℝ} (hp : (k:ℝ)*|cutoffWeight k d (n-t)| ≤ prob)
    (hr : ‖primitiveAngularPole a θ‖^(n+1-t) ≤ rad) :
    scaledPoleValueTerm k n t d θ a ≤ prob*|primitiveOddNumber a| * rad := by
  let w := pairedPoleDenom (cos θ) (sin θ) a
  have hm := angular_pole_sine_norm ((n:ℝ)*θ) θ hS a
  let D := |cutoffWeight k d (n-t)|
  let p := |primitiveOddNumber a|
  let R := ‖w⁻¹‖^(n+1-t)
  have hD : 0 ≤ D := abs_nonneg _
  have hR : 0 ≤ R := pow_nonneg (norm_nonneg _) _
  have ha : 0 ≤ p := abs_nonneg _
  have hK : 0 ≤ (k:ℝ)/sin θ := div_nonneg (Nat.cast_nonneg k) hS.le
  dsimp only [scaledPoleValueTerm]
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  change (k:ℝ)/sin θ*(R*D*_) ≤ prob*p*rad
  calc
    _ ≤ (k:ℝ)/sin θ*(R*D*(sin θ*p)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (mul_nonneg hR hD)) hK
    _ = ((k:ℝ)*D)*p*R := by field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hp ha) hr hR
      (mul_nonneg ((mul_nonneg (Nat.cast_nonneg k) hD).trans hp) ha)

/-- At a regular successor degree, the sine factor falls out by its unit
bound, leaving one inverse angular load. -/
theorem occupation_jump_cap {n k t : ℕ} (hk : 0 < k) (d : ℕ → ℝ)
    {θ : ℝ} (hS : 0 < sin θ) (a : ℤ) {prob rad A : ℝ}
    (hp₀ : 0 ≤ prob) (hr₀ : 0 ≤ rad) (hA : 0 < A) (hs : A ≤ (k:ℝ)*sin θ)
    (hp : k < n+1-t → (k:ℝ)^2*|numeratorDiff k d (n+1-t)| ≤ prob)
    (hr : k < n+1-t → ‖primitiveAngularPole a θ‖^(n+1-t) ≤ rad) :
    scaledRegularTerm k n t d θ a ≤ prob*rad/A := by
  unfold scaledRegularTerm
  split
  next h =>
    let b := |numeratorDiff k d (n+1-t)|
    let R := ‖primitiveAngularPole a θ‖^(n+1-t)
    have hb : 0 ≤ b := abs_nonneg _
    have hR : 0 ≤ R := pow_nonneg (norm_nonneg _) _
    have hs₀ : 0 ≤ (k:ℝ)/sin θ*b*R := mul_nonneg (mul_nonneg (by positivity) hb) hR
    have hkR : (0:ℝ) < k := by exact_mod_cast hk
    have hsin : |sin ((n:ℝ)*θ)| ≤ 1 := abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩
    change (k:ℝ)/sin θ*b*R*|sin ((n:ℝ)*θ)| ≤ _
    calc
      _ ≤ (k:ℝ)/sin θ*b*R := (mul_le_mul_of_nonneg_left hsin hs₀).trans_eq (mul_one _)
      _ = ((k:ℝ)^2*b)*R/((k:ℝ)*sin θ) := by field_simp
      _ ≤ prob*rad/((k:ℝ)*sin θ) := div_le_div_of_nonneg_right
        (mul_le_mul (hp h) (hr h) hR hp₀) (mul_nonneg hkR.le hS.le)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hp₀ hr₀) hA hs
  next => exact div_nonneg (mul_nonneg hp₀ hr₀) hA.le

#print axioms occupation_value_cap
#print axioms occupation_jump_cap
end OpenMathResearch.LongCycleExcedances
