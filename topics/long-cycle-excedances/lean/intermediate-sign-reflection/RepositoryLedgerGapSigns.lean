import WitnessLedger
import RepositoryFastPackedPoint

set_option autoImplicit false
noncomputable section

namespace RepositoryQuotientAudit
open LongCycles WitnessLedger
open OpenMathResearch.LongCycleExcedances OpenMathResearch.LongCycleExcedances.IntegerSign
open OpenMathResearch.LongCycleExcedances.TruncatedRows

def ledgerOldSign (rank : ℕ) : ℤ := if rank % 2 = 1 then 1 else -1

def packedLedgerEndpoint (words : List ℕ) (n : ℕ) (d : Dyadic) (s : ℤ) : Bool :=
  fastCoarseCheck n (d.bits - (d.num.log2 + 1)) d.bits words d.num s ||
    packedPointCheck n words.length (compactCoeff words) d.num (2^d.bits) s

def packedLedgerGap (table : ℕ → List ℕ) (g : Gap) : Bool :=
  let s := ledgerOldSign g.rank
  packedLedgerEndpoint (table g.n) g.n g.a s &&
  packedLedgerEndpoint (table g.n) g.n g.b (-s) &&
  packedLedgerEndpoint (table (g.n+1)) (g.n+1) g.a (-s) &&
  packedLedgerEndpoint (table (g.n+1)) (g.n+1) g.b (-s)

def originalLedgerSign (k n : ℕ) (d : Dyadic) (s : ℤ) : Prop :=
  0 < (s:ℝ) * ((enumerator n k).divX).eval (-(d.value:ℝ))

theorem original_ledger_sign_of_check {k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ 1001)
    (words : List ℕ) (d : Dyadic) (s : ℤ)
    (rows : ∀ i, i < words.length → decode 48 (words[i]?.getD 0) =
      lowerRows 48 k (by omega) (compactCycleWeight k) n i)
    (check : packedLedgerEndpoint words n d s = true) :
    originalLedgerSign k n d s := by
  rcases Bool.or_eq_true_iff.mp check with fast | sharp
  · have h := original_signed_of_fast_packed_words k n (d.bits - (d.num.log2 + 1))
      d.bits hk hn words (d.num:ℤ) s rows fast
    simpa [originalLedgerSign, Dyadic.value] using h
  · have h := original_signed_of_packed_words k n words.length hk hn words
      (d.num:ℤ) (2^d.bits) s rows sharp
    simpa [originalLedgerSign, Dyadic.value] using h

/-- Four strict whole-polynomial signs for a single archived gap. -/
theorem original_ledger_gap_of_check {k : ℕ} (hk : 2 ≤ k)
    (table : ℕ → List ℕ) (g : Gap) (hn : g.n ≤ 1000)
    (rows : ∀ m, m ≤ g.n+1 → ∀ i, i < (table m).length →
      decode 48 ((table m)[i]?.getD 0) =
        lowerRows 48 k (by omega) (compactCycleWeight k) m i)
    (check : packedLedgerGap table g = true) :
    originalLedgerSign k g.n g.a (ledgerOldSign g.rank) ∧
    originalLedgerSign k g.n g.b (-(ledgerOldSign g.rank)) ∧
    originalLedgerSign k (g.n+1) g.a (-(ledgerOldSign g.rank)) ∧
    originalLedgerSign k (g.n+1) g.b (-(ledgerOldSign g.rank)) := by
  have e := Bool.and_eq_true_iff.mp check
  have c := Bool.and_eq_true_iff.mp e.1
  have b := Bool.and_eq_true_iff.mp c.1
  exact ⟨original_ledger_sign_of_check hk (by omega) _ _ _ (rows g.n (by omega)) b.1,
    original_ledger_sign_of_check hk (by omega) _ _ _ (rows g.n (by omega)) b.2,
    original_ledger_sign_of_check hk (by omega) _ _ _ (rows (g.n+1) (by omega)) c.2,
    original_ledger_sign_of_check hk (by omega) _ _ _ (rows (g.n+1) (by omega)) e.2⟩

#print axioms original_ledger_sign_of_check
#print axioms original_ledger_gap_of_check
end RepositoryQuotientAudit
