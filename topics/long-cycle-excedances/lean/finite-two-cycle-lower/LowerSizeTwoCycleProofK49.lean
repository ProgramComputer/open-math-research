import LowerSizeTwoCycleCertificate
import FiniteTwoCyclePrefixRows
import LowerSizeTwoCycleDataK49

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit.LowerSizeTwoCycleCutoff49
open LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances FiniteSigns TruncatedRows
open LowerSizeTwoCycleDataK49

private theorem seed_checked : ∀ i : Fin 8,
    exactListRead (row 49) i.val = compactCycleWeight 49 i.val := by decide +kernel

private theorem recurrence_checked : ∀ m : Fin 97, ∀ i : Fin 8,
    exactListRead (row (49+m.val+1)) i.val =
      exactListStep 49 (49+m.val) (exactListRead (row 49))
        (row (49+m.val)) (row (49+m.val+1-49)) i.val := by decide +kernel

private theorem known_original_prefix {n : ℕ} (hn : n ≤ 146)
    (hl : (row n).length ≤ 8) :
    ∀ i < (row n).length, (coefficient (row n) i:ℝ) = (canonicalReducedRow n 49).coeff i := by
  refine original_prefix_of_stored_recurrence (k:=49) (width:=8) (limit:=146) (by decide) row
    ?_ ?_ ?_ hn hl
  · intro m hm j _
    simp [row,hm,exactListRead]
  · exact fun j hj => seed_checked ⟨j,hj⟩
  · intro m hm hM j hj
    have h := recurrence_checked ⟨m-49,by omega⟩ ⟨j,hj⟩
    have he : 49+(m-49)=m := by omega
    simpa only [he] using h

private theorem row_width {n : ℕ} (hn : 49≤n) (hN : n≤146) : (row n).length ≤ 8 := by
  have ho := row_width_checked ⟨n-49, by omega⟩
  have he : 49+(n-49)=n := by omega
  simp only [he] at ho
  omega

theorem original_pairs {n : ℕ} (hn : 144≤n) (hN : n≤145) :
    StrictNegativeInterlacing (enumerator n 49).divX (enumerator (n+1) 49).divX (n-2) ∧
    WeakRealInterlacing (enumerator n 49) (enumerator (n+1) 49) := by
  have test := windows_checked ⟨n-144,by omega⟩
  have he : 144+(n-144)=n := by omega
  simp only [he] at test
  exact original_lower_size_two_cycle_interlacing_of_checked_windows (n:=n) (k:=49)
    (by omega) (by omega) (by decide) (by omega) (by omega) (row n) (row (n+1))
    (known_original_prefix (n:=n) (by omega) (row_width (n:=n) (by omega) (by omega)))
    (known_original_prefix (n:=n+1) (by omega) (row_width (n:=n+1) (by omega) (by omega)))
    (certificate n).1 (certificate n).2 test

#print axioms original_pairs
end RepositoryQuotientAudit.LowerSizeTwoCycleCutoff49
