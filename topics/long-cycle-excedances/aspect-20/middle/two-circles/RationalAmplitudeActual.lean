import RationalAmplitudeAllHeights
import RationalAmplitudeActualFrequency

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude
open Finset Real

/-- The original contour has a strict radial budget at every intermediate
wide-aspect old row and every admissible height. The certificate uses the
actual cutoff-logarithm coefficients and the old exponent n. -/
theorem actualIntermediateTwoCircleBudget {n k : ℕ} {s : ℝ}
    (hk : 8 ≤ k) (hnlo : 1000 ≤ n) (hnhi : n < 10000) (haspect : 20*k ≤ n)
    (hs : 0 ≤ s) (hphase : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2) :
    TwoCircleBudget n k s (numeratorRadius s)
      (radialAmplitudeCost k (fun j => ‖numeratorLogSeries s j‖)) :=
  HeightBudget.actual (AllHeights.budget checkedFrequencies) hk hnlo hnhi haspect hs hphase

#print axioms actualIntermediateTwoCircleBudget
end OpenMathResearch.LongCycleExcedances.RationalAmplitude
