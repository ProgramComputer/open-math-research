import Cutoff13Geometry
import LedgerCutoff13Original

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace RepositoryQuotientAudit.LedgerCutoff13
open WitnessLedger Real LongCycles OpenMathResearch.LongCycleExcedances

/-- Both certificates use precisely the same original ranks and dyadic endpoints. -/
theorem ledger_placement_identity : CheckedCutoff13Geometry.gaps = ledgerGaps := rfl

/-- The complete archived part of cutoff thirteen supplies genuine intervals
strictly inside its original angular cells, with opposite signs of the old
quotient and the required strict sign at both ends for the actual successor. -/
theorem original_signed_windows (g : Gap) (hg : g ∈ ledgerGaps) :
    g.k = 13 ∧
    exp (-angleCoordinate (integerPhaseAngle g.n g.rank)) < (g.a.value:ℝ) ∧
    (g.a.value:ℝ) < g.b.value ∧
    (g.b.value:ℝ) < exp (-angleCoordinate (integerPhaseAngle g.n (g.rank+1))) ∧
    (enumerator g.n 13).divX.eval (-(g.a.value:ℝ)) *
      (enumerator g.n 13).divX.eval (-(g.b.value:ℝ)) < 0 ∧
    0 < (-1:ℝ)^g.rank * (enumerator (g.n+1) 13).divX.eval (-(g.a.value:ℝ)) ∧
    0 < (-1:ℝ)^g.rank * (enumerator (g.n+1) 13).divX.eval (-(g.b.value:ℝ)) := by
  obtain ⟨hk,signs⟩ := ledgerOriginalSigns g hg
  rw [hk] at signs
  obtain ⟨lo,mid,hi⟩ := CheckedCutoff13Geometry.actual_geometry g (by simpa only [ledger_placement_identity] using hg)
  exact ⟨hk,lo,mid,hi,original_ledger_phase_signs signs⟩

#print axioms ledger_placement_identity
#print axioms original_signed_windows
end RepositoryQuotientAudit.LedgerCutoff13
