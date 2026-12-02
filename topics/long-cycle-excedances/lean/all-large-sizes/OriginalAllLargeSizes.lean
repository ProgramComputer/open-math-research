import RepositoryEarlySector
import OriginalSmallAspectInterlacing
import RepositoryWideInterlacing

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleBounds LongCycleFinite OpenMathResearch.LongCycleExcedances

private theorem large_cutoff_before_two_cycles {n k : ℕ}
    (hk : 55 ≤ k) (hkn : k ≤ n) (h : n < 2*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  by_cases h' : n+1 < 2*k
  · exact original_before_first_split (by omega) hkn h'
  have lower : n = 2*k-1 := by omega
  have upper : 2*k-1+1 = 2*k := by omega
  have degree : 2*k-1-2 = 2*k-3 := by omega
  rw [lower, upper, degree]
  exact original_at_first_split hk

/-- Every admissible unweighted strict-excedance row of lower size at least
10000 and cutoff at least eight strictly interlaces its successor after the
common zero is removed. The original rows weakly interlace. -/
theorem original_all_large_sizes {n k : ℕ} (hn : 10000 ≤ n) (hk : 8 ≤ k) (hkn : k ≤ n) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  by_cases h : n < 2*k
  · exact large_cutoff_before_two_cycles (by omega) hkn h
  by_cases h' : n ≤ 4*k
  · exact original_small_aspect_interlacing hn (by omega) (by omega) h'
  by_cases h'' : n ≤ 48*k
  · exact original_bounded_aspect_interlacing hn (by omega) (by omega) h''
  exact original_wide_aspect_interlacing hn hk (by omega)

/-- At every cutoff at least 5000, the all-large-sizes and one-cycle
regimes overlap, yielding strict reduced and weak original interlacing at
every admissible lower size. This includes the pair at lower size 9999
and cutoff 5000 whose successor first admits two cycles. -/
theorem original_all_sizes_large_cutoff {n k : ℕ} (hk : 5000 ≤ k) (hkn : k ≤ n) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  by_cases large : 10000 ≤ n
  · exact original_all_large_sizes large (by omega) hkn
  exact large_cutoff_before_two_cycles (by omega) hkn (by omega)

#print axioms original_all_large_sizes
#print axioms original_all_sizes_large_cutoff
end RepositoryQuotientAudit
