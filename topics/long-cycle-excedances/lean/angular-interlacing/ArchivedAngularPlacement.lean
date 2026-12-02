import ArchivedAngularFences
import AngularPlacementCheck

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.ArchivedAngles

/-- Every row of the generated finite certificate bounds its actual angular sample. -/
theorem archivedAngularPlacement (f : AngularFence) (hf : f ∈ blocks.flatten) :
    let t := (f.a : ℝ) / f.b
    (f.l : ℝ) / 2^f.d < Real.exp (-(Real.pi * (Real.cos (Real.pi*t) / Real.sin (Real.pi*t)))) ∧
    Real.exp (-(Real.pi * (Real.cos (Real.pi*t) / Real.sin (Real.pi*t)))) < (f.u : ℝ) / 2^f.e := by
  obtain ⟨row, hrow, hmem⟩ := List.mem_flatten.mp hf
  exact angularFence_sound f (List.all_eq_true.mp (List.all_eq_true.mp blocks_ok row hrow) f hmem)

#print axioms archivedAngularPlacement
end OpenMathResearch.LongCycleExcedances.ArchivedAngles
