import ArchivedMixedCriterion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
noncomputable section

namespace RepositoryQuotientAudit
open Real OpenMathResearch.LongCycleExcedances

def cutoff13Entrance (n : ℕ) : ℕ := if n < 255 then 32 else 33

theorem cutoff13_first_middle_rank {n : ℕ} (hn : 251 ≤ n) (hN : n ≤ 259) :
    uniformJoinRank n + 1 = 6 := by
  have lower : (251:ℝ) ≤ n := by exact_mod_cast hn
  have upper : (n:ℝ) ≤ 259 := by exact_mod_cast hN
  have lowerSq : (15:ℝ)^2 ≤ n := by linarith only [lower]
  have upperSq : (n:ℝ) < (17:ℝ)^2 := by linarith only [upper]
  have lo := le_sqrt_of_sq_le lowerSq
  have hi := (sqrt_lt' (by norm_num : (0:ℝ)<17)).mpr upperSq
  have hfloor : uniformJoinRank n = 5 := by
    unfold uniformJoinRank
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> push_cast <;> linarith only [lo,hi]
  rw [hfloor]

private theorem cutoff13_entrance_angle {n : ℕ} (hn : 251 ≤ n) (hN : n ≤ 259) :
    (79:ℝ)/200 ≤ integerPhaseAngle n (cutoff13Entrance n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpi : (157:ℝ)/50 ≤ π := by linarith only [pi_gt_d2]
  unfold cutoff13Entrance integerPhaseAngle
  split
  · rename_i h
    have hu : (n:ℝ) ≤ 254 := by exact_mod_cast (show n ≤ 254 by omega)
    apply (le_div_iff₀ hpos).mpr
    calc
      _ ≤ 79/200 * (254:ℝ) := mul_le_mul_of_nonneg_left hu (by norm_num)
      _ ≤ (157:ℝ)/50 * 32 := by norm_num
      _ ≤ ↑(32:ℕ) * π := by
        norm_num
        linarith only [hpi]
  · have hu : (n:ℝ) ≤ 259 := by exact_mod_cast hN
    apply (le_div_iff₀ hpos).mpr
    calc
      _ ≤ 79/200 * (259:ℝ) := mul_le_mul_of_nonneg_left hu (by norm_num)
      _ ≤ (157:ℝ)/50 * 33 := by norm_num
      _ ≤ ↑(33:ℕ) * π := by
        norm_num
        linarith only [hpi]

/-- The two written high-angle load hypotheses hold from the archived
entrance rank to the center for all nine cutoff-thirteen lower sizes. -/
theorem cutoff13_entrance_loads {n : ℕ} (hn : 251 ≤ n) (hN : n ≤ 259) {θ : ℝ}
    (first : integerPhaseAngle n (cutoff13Entrance n) ≤ θ) (last : θ ≤ π/2) :
    (5:ℝ) ≤ 13*sin θ ∧ 6/5 ≤ (n:ℝ)*sin θ^2 := by
  have thetaLo := (cutoff13_entrance_angle hn hN).trans first
  have hA : (79:ℝ)/200 ∈ Set.Icc (-(π/2)) (π/2) := by
    exact ⟨by linarith only [pi_pos],thetaLo.trans last⟩
  have hB : θ ∈ Set.Icc (-(π/2)) (π/2) := ⟨hA.1.trans thetaLo,last⟩
  have hs := strictMonoOn_sin.monotoneOn hA hB thetaLo
  have ht := sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 79/200)
  have hs' : (5:ℝ)/13 ≤ sin θ := by
    have hrat : (5:ℝ)/13 ≤ 79/200-(79/200)^3/6 := by norm_num
    exact hrat.trans (ht.trans hs)
  refine ⟨by linarith only [hs'],?_⟩
  have hnn : (251:ℝ) ≤ n := by exact_mod_cast hn
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/13) hs' 2
  calc
    (6:ℝ)/5 ≤ 251 * (5/13)^2 := by norm_num
    _ ≤ (n:ℝ)*sin θ^2 := mul_le_mul hnn hsq (by positivity) (by positivity)

#print axioms cutoff13_first_middle_rank
#print axioms cutoff13_entrance_loads
end RepositoryQuotientAudit
