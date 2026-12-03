import OccupationDispatch
import OccupationSlab000
import OccupationSlab001
import OccupationSlab002
import OccupationSlab003
import OccupationSlab004

set_option autoImplicit false
set_option maxHeartbeats 0
namespace OpenMathResearch.LongCycleExcedances.OccupationCertificate

private def earlyRows : List PackedSlab := [
  ⟨Row000.slab,Row000.certificate⟩, ⟨Row001.slab,Row001.certificate⟩,
  ⟨Row002.slab,Row002.certificate⟩, ⟨Row003.slab,Row003.certificate⟩,
  ⟨Row004.slab,Row004.certificate⟩]

private theorem boundary : boundaryCheck (metadata earlyRows)=true := by decide +kernel
private theorem middle : smallCheck (metadata earlyRows)=true := by decide +kernel

/-- The boundary and all four quarter-width aspect slabs use five concrete
numerical certificates. All inequalities here concern the true lower size. -/
theorem early_occupation_certificate {n k : ℕ} (hn : 251 ≤ n) (hk : 0 < k)
    (h : n+1=3*k ∨ (3*k ≤ n ∧ n ≤ 4*k)) : HasCertificate (aspect n k) k 0 := by
  rcases h with he | ⟨hl,hu⟩
  · exact boundary_of_check boundary hn he
  · have hpos : (0:ℚ) < k := by exact_mod_cast hk
    exact three_four_of_check middle hn hk ((le_div_iff₀ hpos).mpr (by exact_mod_cast hl))
      ((div_le_iff₀ hpos).mpr (by exact_mod_cast hu))

#print axioms early_occupation_certificate
end OpenMathResearch.LongCycleExcedances.OccupationCertificate
