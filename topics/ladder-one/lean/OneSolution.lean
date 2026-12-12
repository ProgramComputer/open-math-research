import OneMatching
import OneRoots
open Polynomial OpenMathResearch.OrientedNegativeInterlace
namespace OneLadder

/-- Strict consecutive interlacing for the ordinary matchings of every two-row ladder. -/
theorem original : CapOneStatement.claim := by
  intro n _
  obtain ⟨r,s,hr,hs,h⟩ := allRows n
  simp only [count_eq]
  refine ⟨fun i => -r i, fun i => -s i, hr.1, hs.1,
    fun _ _ h => neg_lt_neg (hr.2.1 h), fun _ _ h => neg_lt_neg (hs.2.1 h),
    fun i => neg_neg_of_pos (hr.2.2.1 i), fun i => neg_neg_of_pos (hs.2.2.1 i),
    hr.2.2.2, hs.2.2.2, fun i => ?_⟩
  exact ⟨neg_lt_neg (h.2 i i.succ rfl), neg_lt_neg (h.1 i i.castSucc rfl)⟩

#print axioms original
#print original
end OneLadder
