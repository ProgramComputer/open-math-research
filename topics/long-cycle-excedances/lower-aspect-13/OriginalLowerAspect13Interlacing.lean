import LowerAspect13Contour
import LowerAspect13Box
import LowerAspect13AllBoxes
import OriginalSmallWideOrderedExterior
import RationalAmplitudeActualFrequency

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances OpenMathResearch.LongCycleExcedances.RationalAmplitude
open LongCycles LongCycleFinite Real

theorem actual_lower_aspect13_budget {n k : ℕ}
    (hn : 251 ≤ n) (hN : n < 1000) (hk : 13 ≤ k) (ha : 13*k ≤ n)
    {s : ℝ} (hs : 0 ≤ s) (hphase : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2) :
    TwoCircleBudgetAt n k 2 s (numeratorRadius s) (lowerAspect13LogCost k s) (13/8) := by
  have hr := numeratorRadius_pos s
  have hrsq : (numeratorRadius s)^2 = s^2+π^2 := sq_sqrt (by positivity)
  have hn' : (n:ℝ) ≤ 999 := by exact_mod_cast (show n ≤ 999 by omega)
  have hp := hphase
  rw [div_pow,←mul_div_assoc,one_le_div (sq_pos_of_pos hr),hrsq] at hp
  have hπ : π ≤ (22/7:ℝ) := by linarith only [pi_lt_d6]
  have hheight : s ≤ 100 := by
    apply le_of_sq_le_sq _ (by norm_num)
    have h := mul_le_mul_of_nonneg_right hn' (sq_nonneg π)
    have hπsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi_pos.le hπ 2)
      (by norm_num : (0:ℝ) ≤ 998)
    nlinarith only [hp,h,hπsq]
  exact lower_all_boxes checkedFrequencies hk (by omega) hk (by omega) hn ha hs
    (by simpa using hs) (by norm_num; exact hheight) hphase

/-- Strict consecutive interlacing of the original lower-size quotient rows
throughout the half-open band from aspect thirteen to aspect twenty. -/
theorem original_lower_aspect13_interlacing {n k : ℕ}
    (hn : 251 ≤ n) (hN : n < 1000) (ha : 13*k ≤ n) (hu : n < 20*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hk : 13 ≤ k := by omega
  exact original_lower_aspect13_of_budget hn hN hk ha (by omega)
    (fun _ => actual_lower_aspect13_budget hn hN hk ha)
    (original_small_wide_ordered_exterior hn hN (by omega) (by omega))

#print axioms actual_lower_aspect13_budget
#print axioms original_lower_aspect13_interlacing
end RepositoryQuotientAudit
