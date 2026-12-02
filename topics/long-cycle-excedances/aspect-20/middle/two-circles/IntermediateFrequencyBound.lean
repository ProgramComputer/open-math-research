import RepositoryLogTiltDiscrete
import IntermediateMomentBound

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Finset Real OpenMathResearch.LongCycleExcedances

/-- The positive terms in the absolute frequency bound for the original
cutoff-log coefficient, with the first omitted mode charged geometrically. -/
theorem original_cutoff_frequency_box {s u r R : ℝ} (hu : 0 < u) (hs : u ≤ s)
    (hr : 0 ≤ r) (hR : r ≤ R) {j k F : ℕ} (hj : 1 ≤ j) (hk : j < k)
    (hcut : ((j-1:ℕ):ℝ) ≤ ((F+1:ℕ):ℝ)*(u/2)) :
    ‖(r:ℂ)^j*(cutoffLogCoefficient k (-exp (-s)) j : ℂ)‖ ≤
      (∑ i ∈ range F, poissonCoefficientTerm u R j (i+1)) +
        poissonCoefficientTerm u R j (F+1)/(1-exp (-u/2)) := by
  exact normalized_moment_frequency_box hu hs hr hR
    (cutoffLogCoefficient_hasSum hj hk (hu.trans_le hs)) hcut

#print axioms original_cutoff_frequency_box
end RepositoryQuotientAudit
