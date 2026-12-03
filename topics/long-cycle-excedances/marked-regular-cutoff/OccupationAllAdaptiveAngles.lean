import OccupationAdaptiveRanges

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances.OccupationCertificate

/-- Above the largest listed cutoff the fourteen closed bands cover the
whole interval of aspects from four through eighteen, including all seams. -/
theorem adaptiveRegion_above_223 {n k : ℕ} (hk : 223 ≤ k) (lo : 4*k ≤ n) (hi : n ≤ 18*k) :
    adaptiveRegion n k=true := by
  simp [adaptiveRegion,adaptiveBounds]
  omega

#print axioms adaptiveRegion_above_223
end OpenMathResearch.LongCycleExcedances.OccupationCertificate
