import OccupationPhysicalEntrance
import OccupationSlab187
import OccupationSlab188
import OccupationSlab189

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances.OccupationCertificate
private def highRows : List (Sigma SlabCertificate) :=
  [⟨Row187.slab,Row187.certificate⟩,⟨Row188.slab,Row188.certificate⟩,⟨Row189.slab,Row189.certificate⟩]

def highPhysicalRegion (n k e v : ℕ) : Bool := highRows.any fun r =>
  decide (r.1.minCutoff ≤ k ∧ r.1.lower ≤ (n:ℚ)/k ∧ (n:ℚ)/k ≤ r.1.upper) &&
    occupationPhysicalCheck r.1 n k e v 10000000


theorem higher_occupation_certificate {n k e v : ℕ} (ok : highPhysicalRegion n k e v=true) :
    ∃ s : Slab, Nonempty (SlabCertificate s) ∧ s.minCutoff ≤ k ∧
      s.lower ≤ (n:ℚ)/k ∧ (n:ℚ)/k ≤ s.upper ∧ occupationPhysicalCheck s n k e v 10000000=true := by
  obtain ⟨r,_,h⟩ := List.any_eq_true.mp ok
  obtain ⟨limits,floors⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hk,lo,hi⟩ := of_decide_eq_true limits
  exact ⟨r.1,⟨r.2⟩,hk,lo,hi,floors⟩

#print axioms higher_occupation_certificate
end OpenMathResearch.LongCycleExcedances.OccupationCertificate
