import OccupationDispatch
import OccupationPhysicalEntrance
import OccupationSlab169
import OccupationSlab170
import OccupationSlab171
import OccupationSlab172
import OccupationSlab173
import OccupationSlab174
import OccupationSlab175
import OccupationSlab176
import OccupationSlab177
import OccupationSlab178
import OccupationSlab179
import OccupationSlab180
import OccupationSlab181
import OccupationSlab182
import OccupationSlab183
import OccupationSlab184
import OccupationSlab185
import OccupationSlab186
set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances.OccupationCertificate

private def rows : List PackedSlab := [
  ⟨Row169.slab,Row169.certificate⟩,
  ⟨Row170.slab,Row170.certificate⟩,
  ⟨Row171.slab,Row171.certificate⟩,
  ⟨Row172.slab,Row172.certificate⟩,
  ⟨Row173.slab,Row173.certificate⟩,
  ⟨Row174.slab,Row174.certificate⟩,
  ⟨Row175.slab,Row175.certificate⟩,
  ⟨Row176.slab,Row176.certificate⟩,
  ⟨Row177.slab,Row177.certificate⟩,
  ⟨Row178.slab,Row178.certificate⟩,
  ⟨Row179.slab,Row179.certificate⟩,
  ⟨Row180.slab,Row180.certificate⟩,
  ⟨Row181.slab,Row181.certificate⟩,
  ⟨Row182.slab,Row182.certificate⟩,
  ⟨Row183.slab,Row183.certificate⟩,
  ⟨Row184.slab,Row184.certificate⟩,
  ⟨Row185.slab,Row185.certificate⟩,
  ⟨Row186.slab,Row186.certificate⟩]

/-- The denominator used for the certified lower sine is ten million.
The aspect and both floor tests refer to the same slab. -/
def physicalRegion (n k e v : ℕ) : Bool := rows.any fun r =>
  decide (r.1.minCutoff ≤ k ∧ r.1.lower ≤ aspect n k ∧ aspect n k ≤ r.1.upper) &&
    occupationPhysicalCheck r.1 n k e v 10000000

theorem physical_occupation_certificate {n k e v : ℕ} (checked : physicalRegion n k e v=true) :
    ∃ s : Slab, Nonempty (SlabCertificate s) ∧ s.minCutoff ≤ k ∧
      s.lower ≤ aspect n k ∧ aspect n k ≤ s.upper ∧ occupationPhysicalCheck s n k e v 10000000=true := by
  obtain ⟨r,_,h⟩ := List.any_eq_true.mp checked
  obtain ⟨limits,physical⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hK,hl,hx⟩ := of_decide_eq_true limits
  exact ⟨r.1,⟨r.2⟩,hK,hl,hx,physical⟩

#print axioms physical_occupation_certificate
end OpenMathResearch.LongCycleExcedances.OccupationCertificate
