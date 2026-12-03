import OccupationPhaseEntrance
import OccupationInstance

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real OccupationCertificate

/-- An integer lower bound for the sine can test the two physical
inequalities of a slab simultaneously. -/
def occupationPhysicalCheck (s : Slab) (n k e v G : ℕ) : Bool :=
  occupationEntranceCheck n G e v && decide (0 < G ∧ 0 < v ∧
    s.angle*(G:ℚ) ≤ (k:ℚ)*v ∧ s.load*(G:ℚ)^2 ≤ (n:ℚ)*(v:ℚ)^2)

/-- The numerator and denominator certify the sine throughout the rest
of the half-axis. The slab's actual load and angle can therefore be used
even when its auxiliary integer angular parameter is larger. -/
theorem occupation_physical_instance {s : Slab} {n k e j v G : ℕ} {θ : ℝ}
    (hs : s.geometry) (hk : s.minCutoff ≤ k) (hl : s.lower ≤ (n:ℚ)/k)
    (hx : (n:ℚ)/k ≤ s.upper) (hn : 0 < n) (he : e ≤ j) (hj : 2*j ≤ n)
    (ht : integerPhaseAngle n j ≤ θ) (hT : θ ≤ π/2)
    (check : occupationPhysicalCheck s n k e v G=true) : OccupationInstance s k n θ := by
  obtain ⟨hsin,more⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨hG,hv,ha,hu⟩ := of_decide_eq_true more
  have hGR : (0:ℝ)<G := by exact_mod_cast hG
  have hvR : (0:ℝ)<v := by exact_mod_cast hv
  have hmin := hs.2.2.1
  have hkQ : (0:ℚ)<k := by exact_mod_cast (show 0<k by omega)
  have ht₀ : 0 ≤ integerPhaseAngle n j := by unfold integerPhaseAngle; positivity
  have hsub := occupation_entrance_sine hn he hj hsin
  have mono := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht₀,pi_pos]) hT ht
  have h' : (v:ℝ)/G ≤ sin θ := (div_le_iff₀ hGR).mpr (by
    rw [mul_comm]
    exact hsub.trans (mul_le_mul_of_nonneg_left mono hGR.le))
  have h₀ := div_pos hvR hGR
  have hangle : (s.angle:ℝ) ≤ (k:ℝ)*((v:ℝ)/G) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hGR).mpr
    exact_mod_cast ha
  have hload : (s.load:ℝ) ≤ (n:ℝ)*((v:ℝ)/G)^2 := by
    rw [div_pow,←mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos hGR)).mpr
    exact_mod_cast hu
  exact ⟨hs,hk,by exact_mod_cast (le_div_iff₀ hkQ).mp hl,
    by exact_mod_cast (div_le_iff₀ hkQ).mp hx,h₀.trans_le h',
    hload.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le h' 2) (Nat.cast_nonneg _)),
    hangle.trans (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _))⟩

#print axioms occupation_physical_instance
end OpenMathResearch.LongCycleExcedances
