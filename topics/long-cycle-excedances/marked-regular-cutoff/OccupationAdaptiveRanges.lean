import OccupationDispatch
import OccupationSlab155
import OccupationSlab156
import OccupationSlab157
import OccupationSlab158
import OccupationSlab159
import OccupationSlab160
import OccupationSlab161
import OccupationSlab162
import OccupationSlab163
import OccupationSlab164
import OccupationSlab165
import OccupationSlab166
import OccupationSlab167
import OccupationSlab168

set_option autoImplicit false
set_option maxHeartbeats 0
namespace OpenMathResearch.LongCycleExcedances.OccupationCertificate

/-- Each pair gives the lower integer aspect and the sufficient cutoff. -/
def adaptiveBounds : List (ℕ × ℕ) :=
  [(4,72),(5,72),(6,74),(7,79),(8,87),(9,98),(10,105),(11,119),
   (12,134),(13,149),(14,166),(15,184),(16,203),(17,223)]

def adaptiveRegion (n k : ℕ) : Bool := adaptiveBounds.any fun b =>
  decide (b.2 ≤ k ∧ b.1*k ≤ n ∧ n ≤ (b.1+1)*k)

private def rows : List PackedSlab := [
  ⟨Row155.slab,Row155.certificate⟩,⟨Row156.slab,Row156.certificate⟩,
  ⟨Row157.slab,Row157.certificate⟩,⟨Row158.slab,Row158.certificate⟩,
  ⟨Row159.slab,Row159.certificate⟩,⟨Row160.slab,Row160.certificate⟩,
  ⟨Row161.slab,Row161.certificate⟩,⟨Row162.slab,Row162.certificate⟩,
  ⟨Row163.slab,Row163.certificate⟩,⟨Row164.slab,Row164.certificate⟩,
  ⟨Row165.slab,Row165.certificate⟩,⟨Row166.slab,Row166.certificate⟩,
  ⟨Row167.slab,Row167.certificate⟩,⟨Row168.slab,Row168.certificate⟩]

private theorem checked : (adaptiveBounds.all fun b => rows.any fun r =>
    decide (r.1.lower ≤ (b.1:ℚ) ∧ ((b.1+1:ℕ):ℚ) ≤ r.1.upper ∧
      r.1.minCutoff ≤ b.2 ∧ r.1.maxCutoff=0 ∧ r.1.minAngle=0))=true := by decide +kernel

theorem adaptive_occupation_certificate {n k : ℕ} (hk : 0 < k) (region : adaptiveRegion n k=true) :
    HasCertificate (aspect n k) k 0 := by
  obtain ⟨b,hb,hregion⟩ := List.any_eq_true.mp region
  obtain ⟨hK,hl,hu⟩ := of_decide_eq_true hregion
  obtain ⟨r,_,hr⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked b hb)
  obtain ⟨hlo,hhi,hmin,hmax,hzero⟩ := of_decide_eq_true hr
  have hpos : (0:ℚ) < k := by exact_mod_cast hk
  have hl' : (b.1:ℚ) ≤ aspect n k := (le_div_iff₀ hpos).mpr (by exact_mod_cast hl)
  have hu' : aspect n k ≤ ((b.1+1:ℕ):ℚ) := (div_le_iff₀ hpos).mpr (by exact_mod_cast hu)
  exact ⟨r.1,⟨r.2⟩,hlo.trans hl',hu'.trans hhi,hmin.trans hK,Or.inl hmax,hzero.le⟩

#print axioms adaptive_occupation_certificate
end OpenMathResearch.LongCycleExcedances.OccupationCertificate
