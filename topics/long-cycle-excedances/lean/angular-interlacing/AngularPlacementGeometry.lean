import AngularGeometry
import AngularRootSelection
import AngularPlacementCheck

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- Match the reduced fraction in a fence to a literal phase of the original row. -/
theorem angularFence_original_phase {n j : ℕ} (hn : 0 < n) (f : AngularFence)
    (ok : f.OK = true) (same : f.a*n = j*f.b) :
    (f.l:ℝ)/2^f.d < exp (-angleCoordinate (integerPhaseAngle n j)) ∧
    exp (-angleCoordinate (integerPhaseAngle n j)) < (f.u:ℝ)/2^f.e := by
  have h := angularFence_sound f ok
  have hh := ok
  simp only [AngularFence.OK, decide_eq_true_eq] at hh
  have hb : (0:ℝ) < f.b := by exact_mod_cast (show 0 < f.b by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : (f.a:ℝ)*n = j*(f.b:ℝ) := by exact_mod_cast same
  have he : π*((f.a:ℝ)/f.b) = integerPhaseAngle n j := by
    unfold integerPhaseAngle
    field_simp
    linear_combination hm
  dsimp only at h
  simpa only [he,angleCoordinate] using h

/-- Integer comparisons with the two extremal fences place the literal endpoints
of a dyadic bracket in the open angular cell used by the original-row theorem. -/
theorem original_phase_bracket_of_fences {n j an ae bn be : ℕ} (hn : 0<n)
    (left right : AngularFence) (hl : left.OK = true) (hr : right.OK = true)
    (hangle : left.a*n = j*left.b) (hangle' : right.a*n = (j+1)*right.b)
    (ha : left.u*2^ae ≤ an*2^left.e) (hb : bn*2^right.d ≤ right.l*2^be) :
    exp (-angleCoordinate (integerPhaseAngle n j)) < (an:ℝ)/2^ae ∧
    (bn:ℝ)/2^be < exp (-angleCoordinate (integerPhaseAngle n (j+1))) := by
  refine ⟨(angularFence_original_phase hn left hl hangle).2.trans_le ?_,
    lt_of_le_of_lt ?_ (angularFence_original_phase hn right hr hangle').1⟩
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast ha
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast hb

#print axioms original_phase_bracket_of_fences
end OpenMathResearch.LongCycleExcedances
