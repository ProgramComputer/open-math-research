import Cutoff13ArchiveRanks
import HighAnglePhaseWindow
import OriginalCutoff13Windows
import OriginalFiniteExterior

set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section

namespace RepositoryQuotientAudit
open WitnessLedger LongCycles LongCycleFinite Real Polynomial OpenMathResearch.LongCycleExcedances
open CheckedArchiveRanks

/-- Rank authentication and the original signed-window proof use precisely
one list of literal lower sizes, cutoffs, ranks and both dyadic endpoints. -/
theorem cutoff13_rank_list_identity : cutoff13Gaps = LedgerCutoff13.ledgerGaps := rfl

/-- Complete strict interlacing for the nine original pairs whose middle
windows are in the cutoff-thirteen archive. -/
theorem original_cutoff13_interlacing {n : ℕ} (hn : 251 ≤ n) (hN : n ≤ 259) :
    StrictNegativeInterlacing (enumerator n 13).divX (enumerator (n+1) 13).divX (n-2) ∧
    WeakRealInterlacing (enumerator n 13) (enumerator (n+1) 13) := by
  apply original_interlacing_of_ledger_and_upper_phases (entrance:=cutoff13Entrance n)
    (gaps:=cutoff13GapsAt n) (by omega) (by decide) (by omega)
  · exact original_small_intermediate_ordered_exterior hn (by omega) (by decide) (by omega)
  · exact cutoff13_archive_ranks hn hN
  · intro g h
    have mem : g ∈ LedgerCutoff13.ledgerGaps := cutoff13_rank_list_identity ▸ (List.mem_filter.mp h).1
    obtain ⟨_,lo,_,hi,_,_,_⟩ := LedgerCutoff13.original_signed_windows g mem
    exact ⟨lo,hi⟩
  · intro g h
    have mem : g ∈ LedgerCutoff13.ledgerGaps := cutoff13_rank_list_identity ▸ (List.mem_filter.mp h).1
    obtain ⟨hk,_,hu,_,hp,h₁,h₂⟩ := LedgerCutoff13.original_signed_windows g mem
    rw [hk]
    exact ⟨Or.inr ⟨hu,hp⟩,h₁,h₂⟩
  · intro j hj hc
    have hj' : 0 < j := by
      have hp : 0 < cutoff13Entrance n := by unfold cutoff13Entrance; split <;> decide
      omega
    have hπ : integerPhaseAngle n j ≤ π/2 := by
      have hnr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hcast : (2:ℝ)*(j:ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
      unfold integerPhaseAngle
      apply (div_le_iff₀ hnr).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hcast pi_pos.le]
    have hfirst := (integerPhaseAngle_strictMono (show 0 < n by omega)).monotone hj
    have load := (cutoff13_entrance_loads hn hN hfirst hπ).1
    apply original_high_angle_window (by decide : 13 ≤ 13) (by omega) hj' hc
    linarith only [load]

#print axioms cutoff13_rank_list_identity
#print axioms original_cutoff13_interlacing
end RepositoryQuotientAudit
