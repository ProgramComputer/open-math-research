import CapAggregateGlue
import SignedOutside

noncomputable section

namespace CapRationalEndpoint

/-- Combine the signed marked-series lower bound with the checked window and
outside-window estimates. -/
theorem nonSplit_of_marked_lower {s : ℕ} (hs : 266 ≤ s)
    (hlower : (1/20:ℝ) ≤ (101/50:ℝ)^s *
      ∑' i, SignedRows.rowTail s i / (23:ℝ)^(i+1)) :
    ∃ n ∈ capWindow s, ¬ (Six.poly s n).Splits := by
  have heq (i : ℕ) : rowTail s i = SignedRows.rowTail s i := rfl
  apply nonSplit_of_tailBounds hs
  · simpa only [heq] using SignedRows.summable_abs_rowTail s
  · simpa only [heq] using hlower
  · simpa only [heq] using SignedRows.short_outside s
  · simpa only [heq] using SignedRows.long_outside s

#print axioms nonSplit_of_marked_lower

end CapRationalEndpoint
