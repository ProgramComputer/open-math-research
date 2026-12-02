import HighAngleOriginalDeterminant
import OriginalDeterminantPhaseWindow

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleBounds LongCycleFinite Real Polynomial Set OpenMathResearch.LongCycleExcedances

/-- The actual high-angle determinant supplies a signed reduced-row singleton
in a real angular cell. The phase rank belongs to the lower size. -/
theorem original_high_angle_window {n k j : ℕ} (hk : 13 ≤ k) (hn : 19*k ≤ n)
    (hj : 0 < j) (hc : j+1 ≤ n/2)
    (hload : (5:ℝ)/13 ≤ sin (integerPhaseAngle n j)) :
    ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
      u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
      intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u := by
  have hn' : 0 < n := by omega
  apply original_phase_window_of_determinant hn' (by omega) hj hc
  intro θ hθ
  let a := integerPhaseAngle n j
  let b := integerPhaseAngle n (j+1)
  have hab : a ≤ b := (integerPhaseAngle_strictMono hn').monotone (Nat.le_succ j)
  have ha := integer_phase_cell_in_half_axis hn' hj hc (left_mem_Icc.mpr hab)
  have hAngle := integer_phase_cell_in_half_axis hn' hj hc hθ
  have ha' : a ∈ Icc (-(π/2)) (π/2) := ⟨by linarith only [pi_pos,ha.1],ha.2⟩
  have hθ' : θ ∈ Icc (-(π/2)) (π/2) := ⟨ha'.1.trans hθ.1,hAngle.2⟩
  have hsin := hload.trans (strictMonoOn_sin.monotoneOn ha' hθ' hθ.1)
  exact (by norm_num : (0:ℝ) < 1/20).trans (original_high_angle_determinant hk hn hsin (cos_nonneg_of_mem_Icc hθ'))

#print axioms original_high_angle_window
end RepositoryQuotientAudit
