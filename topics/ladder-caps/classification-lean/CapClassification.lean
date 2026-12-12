import CapAggregateFinal
import CapClassificationGlue
import CapClassificationPositive
import FiniteGraphRange

namespace FiniteLadderCap

open Polynomial

/-- The exact signed marked tail lower bound is the remaining input to the
classification. Both the finite witnesses and the large-cap obstruction refer
to the same sum over literal graph packings. -/
theorem classification_of_tail_lower
    (hlower : ∀ s : ℕ, 266 ≤ s →
      (1/20:ℝ) ≤ (101/50:ℝ)^s *
        ∑' i, SignedRows.rowTail s i / (23:ℝ)^(i+1)) :
    Claim := by
  apply claim_of_bounds positive
  intro s hs
  by_cases hcap : s ≤ 265
  · obtain ⟨n, hn, hbad⟩ := LadderMark.Finite.finite_graph_witness_range s hs hcap
    exact ⟨n, hn, hbad⟩
  · have hs' : 266 ≤ s := by omega
    obtain ⟨n, hn, hbad⟩ := CapRationalEndpoint.nonSplit_of_marked_lower hs' (hlower s hs')
    have hw := (CapRationalEndpoint.mem_capWindow.mp hn).1
    exact ⟨n, by omega, hbad⟩

#print axioms classification_of_tail_lower

end FiniteLadderCap
