import OriginalProjectionInterlacing
import ProjectionAllDispatch
import RationalAmplitudeActualFrequency

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances.RationalAmplitude

/-- The literal original theorem on the remaining cutoff band at aspects ten through eleven. -/
theorem original_projection10_interlacing {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 1143) (hk : 91 ≤ k) (hK : k ≤ 104)
    (ha : 10*k ≤ n) (hu : n < 11*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) :=
  original_projection_interlacing_of_box (b:=⟨1000,1143,91,104,0,214⟩) hn (by omega) (by omega)
    (by omega) (by omega) ha hu hn hN hk hK rfl (by decide +kernel) (projection10_sound checkedFrequencies)

/-- The literal original theorem on the remaining cutoff band at aspects eleven through twelve. -/
theorem original_projection11_interlacing {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 1415) (hk : 84 ≤ k) (hK : k ≤ 118)
    (ha : 11*k ≤ n) (hu : n < 12*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) :=
  original_projection_interlacing_of_box (b:=⟨1000,1415,84,118,0,238⟩) hn (by omega) (by omega)
    (by omega) (by omega) ha hu hn hN hk hK rfl (by decide +kernel) (projection11_sound checkedFrequencies)

/-- The literal original theorem on the remaining cutoff band at aspects twelve through thirteen. -/
theorem original_projection12_interlacing {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 1728) (hk : 77 ≤ k) (hK : k ≤ 133)
    (ha : 12*k ≤ n) (hu : n < 13*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) :=
  original_projection_interlacing_of_box (b:=⟨1000,1728,77,133,0,262⟩) hn (by omega) (by omega)
    (by omega) (by omega) ha hu hn hN hk hK rfl (by decide +kernel) (projection12_sound checkedFrequencies)

#print axioms original_projection10_interlacing
#print axioms original_projection11_interlacing
#print axioms original_projection12_interlacing
end RepositoryQuotientAudit
