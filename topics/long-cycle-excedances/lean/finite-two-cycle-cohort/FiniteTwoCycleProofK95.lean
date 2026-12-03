import FiniteTwoCycleCertificate
import FiniteTwoCyclePrefixRows
import FiniteTwoCycleDataK95

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit.FiniteTwoCycleCutoff95
open LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances FiniteSigns TruncatedRows
open FiniteTwoCycleDataK95

private theorem seed_checked : ∀ i : Fin 8,
    exactListRead (row 95) i.val = compactCycleWeight 95 i.val := by decide +kernel

private theorem recurrence_checked : ∀ m : Fin 156, ∀ i : Fin 8,
    exactListRead (row (95+m.val+1)) i.val =
      exactListStep 95 (95+m.val) (exactListRead (row 95))
        (row (95+m.val)) (row (95+m.val+1-95)) i.val := by decide +kernel

private theorem known_original_prefix {n : ℕ} (hn : n ≤ 251)
    (hl : (row n).length ≤ 8) :
    ∀ i < (row n).length, (coefficient (row n) i:ℝ) = (canonicalReducedRow n 95).coeff i := by
  refine original_prefix_of_stored_recurrence (k:=95) (width:=8) (limit:=251) (by decide) row
    ?_ ?_ ?_ hn hl
  · intro m hm j _
    simp [row,hm,exactListRead]
  · exact fun j hj => seed_checked ⟨j,hj⟩
  · intro m hm hM j hj
    have h := recurrence_checked ⟨m-95,by omega⟩ ⟨j,hj⟩
    have he : 95+(m-95)=m := by omega
    simpa only [he] using h

private theorem row_width {n : ℕ} (hn : 95≤n) (hN : n≤251) : (row n).length ≤ 8 := by
  have ho := row_width_checked ⟨n-95, by omega⟩
  have he : 95+(n-95)=n := by omega
  simp only [he] at ho
  omega

theorem original_pairs {n : ℕ} (hn : 192≤n) (hN : n≤250) :
    StrictNegativeInterlacing (enumerator n 95).divX (enumerator (n+1) 95).divX (n-2) ∧
    WeakRealInterlacing (enumerator n 95) (enumerator (n+1) 95) := by
  have test := windows_checked ⟨n-192,by omega⟩
  have he : 192+(n-192)=n := by omega
  simp only [he] at test
  exact original_two_cycle_interlacing_of_checked_windows (n:=n) (k:=95)
    (by omega) (by omega) (by decide) (by omega) (by omega) (row n) (row (n+1))
    (known_original_prefix (n:=n) (by omega) (row_width (n:=n) (by omega) (by omega)))
    (known_original_prefix (n:=n+1) (by omega) (row_width (n:=n+1) (by omega) (by omega)))
    (certificate n).1 (certificate n).2 test

#print axioms original_pairs
end RepositoryQuotientAudit.FiniteTwoCycleCutoff95
