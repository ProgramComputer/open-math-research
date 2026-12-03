import OriginalOccupationDeterminant
import OriginalIntermediateDeterminant

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances OccupationCertificate

/-- An eligible arithmetic certificate applies directly to an actual angular
point of the original adjacent rows. -/
theorem original_occupation_middle {n k : ℕ} {θ : ℝ} {s : Slab} (c : SlabCertificate s)
    (hK : s.minCutoff ≤ k) (hK' : s.maxCutoff=0 ∨ k ≤ s.maxCutoff)
    (hl : s.lower ≤ (n:ℚ)/k) (hx : (n:ℚ)/k ≤ s.upper)
    (ha : (s.minAngle:ℝ) ≤ (k:ℝ)*sin θ) (hS : 0 < sin θ) (hC : 0 ≤ cos θ)
    (hu : (6/5:ℝ) ≤ (n:ℝ)*sin θ^2) : 0 < scaledOriginalDeterminant k n θ := by
  have hm := c.geometry.2.2.1
  have hk : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlo : (s.lower:ℝ)*(k:ℝ) ≤ n := by exact_mod_cast (le_div_iff₀ hk).mp hl
  have hhi : (n:ℝ) ≤ (s.upper:ℝ)*k := by exact_mod_cast (div_le_iff₀ hk).mp hx
  obtain ⟨hload,hangle⟩ := occupation_slab_load s c.geometry hK hK' hlo hhi hS hu ha
  exact original_occupation_determinant ⟨c.geometry,hK,hlo,hhi,hS,hload,hangle⟩ c hC

/-- All-angle slabs require no upper cutoff or additional angular floor.
Their determinant gives the complete strict negative quotient root lists. -/
theorem original_occupation_interlacing {n k : ℕ} (hn : 251 ≤ n) (hN : n < 10000) (hk : 8 ≤ k)
    (hkn : 2*k ≤ n) (haspect : n ≤ 20*k) (s : Slab) (c : SlabCertificate s)
    (hK : s.minCutoff ≤ k) (hK' : s.maxCutoff=0 ∨ k ≤ s.maxCutoff)
    (hl : s.lower ≤ (n:ℚ)/k) (hx : (n:ℚ)/k ≤ s.upper) (ha : s.minAngle=0) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_bounded_intermediate_interlacing_of_determinant hn hN hk hkn haspect
  intro θ hS hC hu
  exact original_occupation_middle c hK hK' hl hx (by rw [ha,Nat.cast_zero]; positivity) hS hC hu

#print axioms original_occupation_middle
#print axioms original_occupation_interlacing
end RepositoryQuotientAudit
