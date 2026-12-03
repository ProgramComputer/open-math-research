import MidAspectContour
import MidAspectHarmonic
import LowerAspect13Box
import MidAspect15Minor
import MidAspect16Minor
import MidAspectAllBoxes
import RationalAmplitudeActualFrequency

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances OpenMathResearch.LongCycleExcedances.RationalAmplitude
open OpenMathResearch.IntermediateMinorPoles LongCycles LongCycleFinite Real

/-- Original fixed-cutoff consecutive interlacing for old sizes 1000 through
3000 on the half-open aspect-fifteen to aspect-eighteen band. -/
theorem original_mid_aspect15_interlacing {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 3000) (ha : 15*k ≤ n) (hu : n < 18*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hk : 56 ≤ k := by omega
  have hK : k ≤ 200 := by omega
  have hheight (s : ℝ) (hs : 0 ≤ s) (hp : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2) : s ≤ 173 :=
    original_contour_height_le hs hp (N := 3000) (by exact_mod_cast hN)
      (by norm_num) (by norm_num) (by norm_num)
  apply original_mid_aspect_of_budgets hn (by omega) (by omega) (by omega) (by omega)
    hn ha (mid_aspect_radial_harmonic hk (by omega))
  · intro s hs hp
    exact mid_aspect15_all_boxes checkedFrequencies (by omega) hk hK hn ha hs
      (by simpa using hs) (by norm_num; exact hheight s hs hp) hp
  · intro s hlo hp
    exact mid_aspect15_checked_box hk hK hlo (hheight s (by linarith only [hlo]) hp)

/-- Original fixed-cutoff consecutive interlacing for old sizes 3001 through
3995 on the half-open aspect-sixteen to aspect-eighteen band. -/
theorem original_mid_aspect16_interlacing {n k : ℕ}
    (hn : 3001 ≤ n) (hN : n ≤ 3995) (ha : 16*k ≤ n) (hu : n < 18*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hk : 167 ≤ k := by omega
  have hK : k ≤ 249 := by omega
  have hheight (s : ℝ) (hs : 0 ≤ s) (hp : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2) : s ≤ 199 :=
    original_contour_height_le hs hp (N := 3995) (by exact_mod_cast hN)
      (by norm_num) (by norm_num) (by norm_num)
  apply original_mid_aspect_of_budgets (by omega) (by omega) (by omega) (by omega) (by omega)
    hn ha (mid_aspect_radial_harmonic (by omega) hK)
  · intro s hs hp
    exact mid_aspect16_all_boxes checkedFrequencies (by omega) hk hK hn ha hs
      (by simpa using hs) (by norm_num; exact hheight s hs hp) hp
  · intro s hlo hp
    exact mid_aspect16_checked_box hk hK hlo (hheight s (by linarith only [hlo]) hp)

#print axioms original_mid_aspect15_interlacing
#print axioms original_mid_aspect16_interlacing
end RepositoryQuotientAudit
