import RepositoryLedgerGapSigns

set_option autoImplicit false
noncomputable section

namespace RepositoryQuotientAudit
open WitnessLedger
open OpenMathResearch.LongCycleExcedances.TruncatedRows

/-- The same gap can use a shorter verified coefficient prefix at all four endpoints. -/
def packedLedgerGapPrefix (table : ℕ → List ℕ) (width : ℕ) (gap : Gap) : Bool :=
  packedLedgerGap (fun n => (table n).take width) gap

theorem original_ledger_gap_of_prefix_check {k : ℕ} (hk : 2 ≤ k)
    (table : ℕ → List ℕ) (width : ℕ) (gap : Gap) (hn : gap.n ≤ 1000)
    (rows : ∀ m, m ≤ gap.n+1 → ∀ i, i < (table m).length →
      decode 48 ((table m)[i]?.getD 0) =
        lowerRows 48 k (by omega) (compactCycleWeight k) m i)
    (check : packedLedgerGapPrefix table width gap = true) :
    originalLedgerSign k gap.n gap.a (ledgerOldSign gap.rank) ∧
    originalLedgerSign k gap.n gap.b (-(ledgerOldSign gap.rank)) ∧
    originalLedgerSign k (gap.n+1) gap.a (-(ledgerOldSign gap.rank)) ∧
    originalLedgerSign k (gap.n+1) gap.b (-(ledgerOldSign gap.rank)) := by
  apply original_ledger_gap_of_check hk (fun n => (table n).take width) gap hn _ check
  intro m hm i hi
  rw [List.getElem?_take_of_lt (hi.trans_le (List.length_take_le ..))]
  exact rows m hm i (hi.trans_le (List.length_take_le' ..))

#print axioms original_ledger_gap_of_prefix_check
end RepositoryQuotientAudit
