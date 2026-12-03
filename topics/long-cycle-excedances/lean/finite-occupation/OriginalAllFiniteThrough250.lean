import OriginalFiniteCoverDispatch
import CutoffEightFinitePrefix
import ActiveCutoffNineProof
import FiniteTwoCycleRange
import LowerTwoCycleRange
import FiniteResidualRange
import FiniteOccupationRange

set_option autoImplicit false
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite

/-- All original adjacent pairs in the finite branch after the first two-cycle split. -/
theorem original_interlacing_through250_after_first_split {n k : ℕ}
    (hk : 8 ≤ k) (hn : 2*k ≤ n) (hN : n ≤ 250) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  let P (m c : ℕ) :=
    StrictNegativeInterlacing (enumerator m c).divX (enumerator (m+1) c).divX (m-2) ∧
    WeakRealInterlacing (enumerator m c) (enumerator (m+1) c)
  apply original_finite_scope_dispatch P _ ActiveCutoffNine.original_cutoff_nine_36
    ActiveCutoffNine.original_cutoff_nine_37 _ _ _ _ _ _ _ hk hn hN
  · exact CutoffEightBlock.original_strict_and_weak_cutoff8_sizes32_250
  · intro m c h₈ h₁₁ certificate
    apply original_short_finite_residual h₈ h₁₁
    interval_cases c <;> simp [shortLowPair,finiteResidualOldSizes] at * <;> omega
  · exact fun _ _ h₁ h₂ h₃ h₄ => original_interlacing_two_cycle_144_through191 h₁ h₂ h₃ h₄
  · exact fun _ _ h₁ h₂ h₃ h₄ => original_interlacing_two_cycle_through250 h₁ h₂ h₃ h₄
  · exact fun _ _ h₁ h₂ h₃ h₄ => original_finite_occupation_at_least_three_minus_one h₁ h₂ h₃ h₄
  · exact fun _ _ h₁ h₂ h₃ h₄ => original_finite_occupation_below_three h₁ h₂ h₃ h₄
  · exact fun _ h₁ h₂ => original_finite_occupation_double_boundary h₁ h₂
  · intro m c h₉ h₁₂ certificate
    apply original_finite_occupation_low_cutoffs h₉ h₁₂
    interval_cases c <;> simpa only [occupiedSmallCutoffPair,finiteOccupationLowSize] using certificate

#print axioms original_interlacing_through250_after_first_split
end RepositoryQuotientAudit
