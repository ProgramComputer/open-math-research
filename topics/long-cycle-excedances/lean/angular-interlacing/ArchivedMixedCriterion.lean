import ArchivedRankSlice
import IntermediateMixedWindows

set_option autoImplicit false
noncomputable section

namespace RepositoryQuotientAudit
open WitnessLedger LongCycles LongCycleFinite Real Polynomial OpenMathResearch.LongCycleExcedances

/-- Both archived dyadics are inside the actual open phase cell. -/
def withinLedgerPhaseCell (gap : Gap) : Prop :=
  exp (-angleCoordinate (integerPhaseAngle gap.n gap.rank)) < (gap.a.value : ℝ) ∧
  (gap.b.value : ℝ) < exp (-angleCoordinate (integerPhaseAngle gap.n (gap.rank+1)))

/-- A complete checked initial block of phase ranks supplies its window at
the literal rank, with both actual permutation sizes preserved. -/
theorem phase_window_of_ledger_rank {n k lo upper rank : ℕ} {gaps : List Gap}
    (keys : rankIntervalCheck k n lo upper gaps = true)
    (phase : ∀ gap ∈ gaps, withinLedgerPhaseCell gap)
    (signs : ∀ gap ∈ gaps, intermediateWindow (enumerator gap.n gap.k).divX
      (enumerator (gap.n+1) gap.k).divX gap.rank gap.a.value gap.b.value)
    (hlo : lo ≤ rank) (hupper : rank < upper) :
    ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n rank)) < l ∧
      u < exp (-angleCoordinate (integerPhaseAngle n (rank+1))) ∧
      intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX rank l u := by
  obtain ⟨gap,hmem,hk,hn,hj⟩ := gap_of_rankIntervalCheck keys hlo hupper
  have located := phase gap hmem
  have window := signs gap hmem
  simp only [withinLedgerPhaseCell,hn,hj] at located
  rw [hk,hn,hj] at window
  exact ⟨gap.a.value,gap.b.value,located.1,located.2,window⟩

/-- Join the checked exterior roots, an initial interval of archived phase
windows, and the analytic windows at and above the entrance rank. -/
theorem original_interlacing_of_ledger_and_upper_phases {n k entrance : ℕ} {gaps : List Gap}
    (hn : 144 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (front : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i))
    (keys : rankIntervalCheck k n (uniformJoinRank n+1) entrance gaps = true)
    (phase : ∀ gap ∈ gaps, withinLedgerPhaseCell gap)
    (signs : ∀ gap ∈ gaps, intermediateWindow (enumerator gap.n gap.k).divX
      (enumerator (gap.n+1) gap.k).divX gap.rank gap.a.value gap.b.value)
    (upper : ∀ j : ℕ, entrance ≤ j → j+1 ≤ n/2 →
      ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
        u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
        intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_interlacing_of_mixed_phase_cells hn hk hkn front
  intro j hj hhalf
  by_cases h : j < entrance
  · exact phase_window_of_ledger_rank keys phase signs hj h
  · exact upper j (by omega) hhalf

#print axioms phase_window_of_ledger_rank
#print axioms original_interlacing_of_ledger_and_upper_phases
end RepositoryQuotientAudit
