import IntermediateAspect18Contour
import LowerAspect13Phase
import LowerAspect13Trace
import LowerAspect13MinorSums

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances OpenMathResearch.LongCycleExcedances.RationalAmplitude
open LongCycles LongCycleFinite Real Finset

/-- The lower-size original root lists follow from the joint middle
contour and the exterior witnesses before the four-fifths sample. -/
theorem original_lower_aspect13_of_budget {n k : ℕ}
    (hn : 251 ≤ n) (hN : n < 1000) (hk : 13 ≤ k) (ha : 13*k ≤ n) (hu : n ≤ 20*k)
    (budget : ∀ s : ℝ, 0 ≤ s → 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2 →
      TwoCircleBudgetAt n k 2 s (numeratorRadius s) (lowerAspect13LogCost k s) (13/8))
    (exterior : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-smallWideJoinLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  let b := smallWideJoinLog n
  have hb : 0 ≤ b := (show 0 ≤ (12/5:ℝ)*sqrt n by positivity).trans
    (small_wide_join_geometry hn).2.2.1.le
  apply original_wide_interlacing_of_signs_before_sample (by omega) (by omega) hb
    (small_wide_join_geometry hn).2.2.2.2.le _
    (original_lower_aspect13_join_phase hn hk ha) exterior
  intro s hs _p _r _S _T _U _a _Y hphase
  have hphase' : 1 ≤ (n:ℝ)*(π/‖fourierRowPole s 0‖)^2 := hphase
  have hp := hphase'
  rw [original_principal_radius] at hp
  obtain ⟨R,hlo,hhi,hreg,hB⟩ := lower_aspect13_boundary_of_budget hk (by omega) hs (budget s hs hp)
  obtain ⟨M₀,M₁,hM,hB₀,hB₁,hhalf,hjoint⟩ :=
    original_lower_aspect13_minor_caps hn hN hk ha hu hs hhi hphase'
  have hρ : 0 < ‖fourierRowPole s 0‖ := by
    rw [original_principal_radius]
    exact numeratorRadius_pos s
  exact original_signs_at_fourier_contour (by omega) hs (hρ.trans hlo) hlo hreg
    hB hM hB₀ hB₁ hhalf hjoint

#print axioms original_lower_aspect13_of_budget
end RepositoryQuotientAudit
