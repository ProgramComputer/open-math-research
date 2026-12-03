import LowerAspect13Harmonic

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem cost56 : ∀ i : Fin 22, radialHarmonicCost (i.val+56) ≤ 19/2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem cost78 : ∀ i : Fin 44, radialHarmonicCost (i.val+78) ≤ 19/2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem cost122 : ∀ i : Fin 44, radialHarmonicCost (i.val+122) ≤ 19/2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem cost166 : ∀ i : Fin 44, radialHarmonicCost (i.val+166) ≤ 19/2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem cost210 : ∀ i : Fin 40, radialHarmonicCost (i.val+210) ≤ 19/2 := by decide +kernel

theorem mid_aspect_radial_harmonic {k : ℕ} (hk : 56 ≤ k) (hK : k ≤ 249) :
    radialHarmonicCost k ≤ 19/2 := by
  by_cases h₀ : k < 78
  · let i : Fin 22 := ⟨k-56, by omega⟩
    simpa only [i,Nat.sub_add_cancel hk] using cost56 i
  by_cases h₁ : k < 122
  · let i : Fin 44 := ⟨k-78, by omega⟩
    simpa only [i,Nat.sub_add_cancel (by omega : 78 ≤ k)] using cost78 i
  by_cases h₂ : k < 166
  · let i : Fin 44 := ⟨k-122, by omega⟩
    simpa only [i,Nat.sub_add_cancel (by omega : 122 ≤ k)] using cost122 i
  by_cases h₃ : k < 210
  · let i : Fin 44 := ⟨k-166, by omega⟩
    simpa only [i,Nat.sub_add_cancel (by omega : 166 ≤ k)] using cost166 i
  · let i : Fin 40 := ⟨k-210, by omega⟩
    simpa only [i,Nat.sub_add_cancel (by omega : 210 ≤ k)] using cost210 i

#print axioms mid_aspect_radial_harmonic
end OpenMathResearch.LongCycleExcedances
