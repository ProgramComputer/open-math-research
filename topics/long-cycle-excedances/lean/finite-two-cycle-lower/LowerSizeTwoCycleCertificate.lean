import FiniteTwoCycleCertificate
import LowerSizeTwoCycleDeterminant

set_option autoImplicit false

namespace RepositoryQuotientAudit
open LongCycles
open LongCycleFinite (StrictNegativeInterlacing)
open OpenMathResearch.LongCycleExcedances FinitePrefix FiniteSigns

private theorem lower_size_two_cycle_rank {n : ℕ} (hn : 144 ≤ n) (hN : n < 192) :
    uniformJoinRank n = frontCount n := by
  have hlo : (144:ℝ) ≤ n := by exact_mod_cast hn
  have hhi : (n:ℝ) < 192 := by exact_mod_cast hN
  have h12 : (12:ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith only [hlo])
  have h14 : Real.sqrt n < 14 := (Real.sqrt_lt' (by norm_num : (0:ℝ)<14)).mpr (by linarith only [hhi])
  rw [frontCount,if_pos (show n ≤ 204 by omega)]
  unfold uniformJoinRank
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor <;> linarith only [h12,h14]

/-- The same exact short prefixes now supply every original proof obligation
in a checked two-cycle pair between old sizes 144 and 191. -/
theorem original_lower_size_two_cycle_interlacing_of_checked_windows {n k : ℕ}
    (hn : 144 ≤ n) (hN : n < 192) (hk : 2 ≤ k) (hlo : 2*k ≤ n) (hhi : n+1 < 3*k)
    (p q : List ℕ)
    (hp : ∀ i < p.length, (coefficient p i:ℝ) = (canonicalReducedRow n k).coeff i)
    (hq : ∀ i < q.length, (coefficient q i:ℝ) = (canonicalReducedRow (n+1) k).coeff i)
    (seamBits : ℕ) (windows : List FinitePrefix.Window) (h : windowsOK n seamBits p q windows = true) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) :=
  original_interlacing_of_two_cycle_prefix_and_determinant hn hk (by omega)
    (lower_size_two_cycle_rank hn hN) (fun θ hsin hcos hB =>
      lower_size_two_cycle_determinant hn hN.le hk hlo hhi hsin hcos hB)
    p q hp hq seamBits windows h

#print axioms original_lower_size_two_cycle_interlacing_of_checked_windows
end RepositoryQuotientAudit
