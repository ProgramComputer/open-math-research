import LowerAspect13Harmonic

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem first : ∀ i : Fin 39, radialHarmonicCost (i.val+72) ≤ 183/20 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem second : ∀ i : Fin 38, radialHarmonicCost (i.val+111) ≤ 183/20 := by decide +kernel

theorem companion_radial_harmonic {k : ℕ} (hk : 72 ≤ k) (hK : k ≤ 148) :
    radialHarmonicCost k ≤ 183/20 := by
  by_cases h : k < 111
  · let i : Fin 39 := ⟨k-72, by omega⟩
    simpa only [i,Nat.sub_add_cancel hk] using first i
  · let i : Fin 38 := ⟨k-111, by omega⟩
    simpa only [i,Nat.sub_add_cancel (by omega : 111 ≤ k)] using second i

#print axioms companion_radial_harmonic
end OpenMathResearch.LongCycleExcedances
