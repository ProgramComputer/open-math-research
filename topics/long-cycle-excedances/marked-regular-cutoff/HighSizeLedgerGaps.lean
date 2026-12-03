import HighSizeLedgerSign

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open WitnessLedger OpenMathResearch.LongCycleExcedances.TruncatedRows

def highLedgerGapPrefix (table : ℕ → List ℕ) (width : ℕ) (g : Gap) : Bool :=
  let old := (table g.n).take width
  let next := (table (g.n+1)).take width
  let s := ledgerOldSign g.rank
  highSizePoint g.n old g.a s && highSizePoint g.n old g.b (-s) &&
    highSizePoint (g.n+1) next g.a (-s) && highSizePoint (g.n+1) next g.b (-s)

theorem original_high_ledger_gap_prefix {k : ℕ} (hk : 2 ≤ k)
    (table : ℕ → List ℕ) (width : ℕ) (g : Gap) (hn : g.n+1 ≤ 16384)
    (rows : ∀ n, n ≤ g.n+1 → ∀ i < (table n).length,
      decode 48 ((table n)[i]?.getD 0) = lowerRows 48 k (by omega) (compactCycleWeight k) n i)
    (checked : highLedgerGapPrefix table width g=true) :
    originalLedgerSign k g.n g.a (ledgerOldSign g.rank) ∧
    originalLedgerSign k g.n g.b (-(ledgerOldSign g.rank)) ∧
    originalLedgerSign k (g.n+1) g.a (-(ledgerOldSign g.rank)) ∧
    originalLedgerSign k (g.n+1) g.b (-(ledgerOldSign g.rank)) := by
  have reads {n : ℕ} (h : n ≤ g.n+1) {i : ℕ} (hi : i < ((table n).take width).length) :
      decode 48 (((table n).take width)[i]?.getD 0) =
        lowerRows 48 k (by omega) (compactCycleWeight k) n i := by
    rw [List.getElem?_take_of_lt (hi.trans_le (List.length_take_le ..))]
    exact rows n h i (hi.trans_le (List.length_take_le' ..))
  obtain ⟨h,d⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨h,c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨original_high_size_ledger_sign hk (by omega) _ _ _ (fun _ hi => reads (by omega) hi) a,
    original_high_size_ledger_sign hk (by omega) _ _ _ (fun _ hi => reads (by omega) hi) b,
    original_high_size_ledger_sign hk hn _ _ _ (fun _ hi => reads le_rfl hi) c,
    original_high_size_ledger_sign hk hn _ _ _ (fun _ hi => reads le_rfl hi) d⟩

#print axioms original_high_ledger_gap_prefix
end RepositoryQuotientAudit
