import OriginalIntermediateTwoCircleTrace
import RepositoryIntermediateWideCenteredRows
import RationalAmplitudeActual

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances LongCycles LongCycleFinite Real
open OpenMathResearch.LongCycleExcedances.RationalAmplitude

theorem original_intermediate_aspect20_boundary {n k : ℕ}
    (hn : 251 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (ha : 20*k ≤ n)
    (s : ℝ) (hs : 0 ≤ s) : IntermediateWideBoundaryBounds n k s := by
  intro hphase
  have hphase' : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2 := by
    simpa only [original_principal_radius] using hphase
  obtain ⟨R,δ,hlt,hcap,hδ,hδhalf,hgap,hbudget⟩ :=
    actualIntermediateTwoCircleBudget hk hn hN ha hs hphase'
  have hregular (l : ℤ) : ‖fourierRowPole s l‖ ≠ R := by
    intro h
    have he := hgap (fourierRowPole s l) h l
    rw [← original_row_pole_eq_point s l,sub_self,norm_zero] at he
    exact (not_le_of_gt hδ) he
  rw [← original_principal_radius s] at hlt hcap
  refine ⟨R,hlt,hcap,hregular,
    original_fourier_boundary_pair_of_scaled_trace (by omega) hs hlt.le ?_⟩
  exact original_scaled_trace_of_circle_budget (by omega) hs
    ((numeratorRadius_pos s).trans (by simpa only [original_principal_radius] using hlt))
    hδ (hδhalf.trans (by norm_num)) (by simpa only [original_principal_radius] using hcap)
    hgap le_rfl hbudget.le

/-- Strict consecutive interlacing of the literal quotient rows for the
intermediate sizes at aspect ratio at least twenty. -/
theorem original_intermediate_aspect20_interlacing {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (ha : 20*k ≤ n) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) :=
  original_intermediate_aspect20_interlacing_of_boundary hn hN hk ha
    (original_intermediate_aspect20_boundary (by omega) hN hk ha)

#print axioms original_intermediate_aspect20_boundary
#print axioms original_intermediate_aspect20_interlacing
end RepositoryQuotientAudit
