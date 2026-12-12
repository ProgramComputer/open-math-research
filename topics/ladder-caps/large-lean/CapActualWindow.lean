import CapLower
import SignedOutside
import CapAggregateGlue

noncomputable section

namespace CapSum

theorem row_tail_lower (s : ℕ) (hs : 6 ≤ s) :
    (1/20:ℝ) ≤ (101/50:ℝ)^s * ∑' i, SignedRows.rowTail s i / (23:ℝ)^(i+1) :=
  actual_lower s hs

theorem large_cap_witness {s : ℕ} (hs : 266 ≤ s) :
    ∃ n ∈ CapRationalEndpoint.capWindow s, ¬ (Six.poly s n).Splits :=
  CapRationalEndpoint.nonSplit_of_tailBounds hs (SignedRows.summable_abs_rowTail s)
    (row_tail_lower s (by omega)) (SignedRows.short_outside s) (SignedRows.long_outside s)

#print axioms large_cap_witness

end CapSum
