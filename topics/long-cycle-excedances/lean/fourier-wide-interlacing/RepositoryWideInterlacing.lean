import RepositoryWideRootTransfer
import RepositoryAllWideCenteredRows

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances LongCycles Real
open LongCycleBounds LongCycleFinite

/-- The literal consecutive permutation rows interlace at every cutoff at
least eight when the lower size is at least 10000 and at least 48 times the cutoff.
The quotients obtained by removing their common zero interlace strictly. -/
theorem original_wide_aspect_interlacing {n k : ℕ} (hn : 10000 ≤ n) (hk : 8 ≤ k)
    (hratio : 48*k ≤ n) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_wide_aspect_interlacing_of_centered hn hk hratio
  intro s hs
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hratio' : (48 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hratio
  exact original_all_wide_centered_rows hn hk hs ((le_div_iff₀ hkpos).mpr hratio')

#print axioms original_wide_aspect_interlacing
end RepositoryQuotientAudit
