import MidAspectContour
import MidAspectHarmonic
import CompanionRadial
import LowerAspect13Box
import CompanionAspect13Minor
import CompanionAspect14Minor
import CompanionAllBoxes
import RationalAmplitudeActualFrequency

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances OpenMathResearch.LongCycleExcedances.RationalAmplitude
open OpenMathResearch.IntermediateMinorPoles LongCycles LongCycleFinite Real

/-- Consecutive interlacing for the original rows on the indicated aspect band. -/
theorem original_companion_aspect13_interlacing {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 2071) (hK : k ≤ 148) (ha : 13*k ≤ n) (hu : n < 14*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hk : 72 ≤ k := by omega
  have hheight (s : ℝ) (hp : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2) : s ≤ 143 :=
    original_contour_height_le hp (N := 2071) (by exact_mod_cast hN)
      (by norm_num) (by norm_num) (by norm_num)
  apply original_mid_aspect_of_budgets hn (by omega) (by omega) (by omega) (by omega)
    hn ha (companion_radial_harmonic hk hK)
  · intro s hs hp
    exact companion_aspect13_all_boxes checkedFrequencies (by omega) hk hK hn ha hs
      (by simpa using hs) (by norm_num; exact hheight s hp) hp
  · intro s hlo hp
    exact companion_aspect13_checked_box hk hK hlo (hheight s hp)

/-- Consecutive interlacing for the original rows on the indicated aspect band. -/
theorem original_companion_aspect14_interlacing {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 2474) (hK : k ≤ 165) (ha : 14*k ≤ n) (hu : n < 15*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hk : 67 ≤ k := by omega
  have hheight (s : ℝ) (hp : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2) : s ≤ 157 :=
    original_contour_height_le hp (N := 2474) (by exact_mod_cast hN)
      (by norm_num) (by norm_num) (by norm_num)
  apply original_mid_aspect_of_budgets hn (by omega) (by omega) (by omega) (by omega)
    hn ha (mid_aspect_radial_harmonic (by omega) (by omega))
  · intro s hs hp
    exact companion_aspect14_all_boxes checkedFrequencies (by omega) hk hK hn ha hs
      (by simpa using hs) (by norm_num; exact hheight s hp) hp
  · intro s hlo hp
    exact companion_aspect14_checked_box hk hK hlo (hheight s hp)

#print axioms original_companion_aspect13_interlacing
#print axioms original_companion_aspect14_interlacing
end RepositoryQuotientAudit
