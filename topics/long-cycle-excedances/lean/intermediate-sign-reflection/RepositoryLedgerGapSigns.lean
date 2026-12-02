import WitnessLedger
import RepositoryFastPackedPoint

set_option autoImplicit false
noncomputable section

namespace RepositoryQuotientAudit
open LongCycles WitnessLedger
open OpenMathResearch.LongCycleExcedances OpenMathResearch.LongCycleExcedances.IntegerSign
open OpenMathResearch.LongCycleExcedances.TruncatedRows

def ledgerOldSign (rank : ℕ) : ℤ := if rank % 2 = 1 then 1 else -1

def packedLedgerEndpoint (words : List ℕ) (n : ℕ) (d : WitnessLedger.Dyadic) (s : ℤ) : Bool :=
  fastCoarseCheck n (d.bits - (d.num.log2 + 1)) d.bits words d.num s ||
    packedPointCheck n words.length (compactCoeff words) d.num (2^d.bits) s

def packedLedgerGap (table : ℕ → List ℕ) (g : Gap) : Bool :=
  let s := ledgerOldSign g.rank
  packedLedgerEndpoint (table g.n) g.n g.a s &&
  packedLedgerEndpoint (table g.n) g.n g.b (-s) &&
  packedLedgerEndpoint (table (g.n+1)) (g.n+1) g.a (-s) &&
  packedLedgerEndpoint (table (g.n+1)) (g.n+1) g.b (-s)

def originalLedgerSign (k n : ℕ) (d : WitnessLedger.Dyadic) (s : ℤ) : Prop :=
  0 < (s:ℝ) * ((enumerator n k).divX).eval (-(d.value:ℝ))

theorem original_ledger_sign_of_check {k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ 1001)
    (words : List ℕ) (d : WitnessLedger.Dyadic) (s : ℤ)
    (rows : ∀ i, i < words.length → decode 48 (words[i]?.getD 0) =
      lowerRows 48 k (by omega) (compactCycleWeight k) n i)
    (check : packedLedgerEndpoint words n d s = true) :
    originalLedgerSign k n d s := by
  rcases Bool.or_eq_true_iff.mp check with fast | sharp
  · have h := original_signed_of_fast_packed_words k n (d.bits - (d.num.log2 + 1))
      d.bits hk hn words (d.num:ℤ) s rows fast
    simpa [originalLedgerSign, WitnessLedger.Dyadic.value] using h
  · have h := original_signed_of_packed_words k n words.length hk hn words
      (d.num:ℤ) (2^d.bits) s rows sharp
    simpa [originalLedgerSign, WitnessLedger.Dyadic.value] using h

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

theorem cast_neg_ledgerOldSign (j : ℕ) :
    ((-ledgerOldSign j : ℤ) : ℝ) = (-1 : ℝ)^j := by
  rw [show j = 2*(j/2) + j%2 by omega] at ⊢
  have parity : (2*(j/2) + j%2) % 2 = j%2 := by omega
  have heven : (-1 : ℝ)^(2*(j/2)) = 1 := by rw [pow_mul]; norm_num
  rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with even | odd
  · rw [ledgerOldSign, parity, pow_add, heven, even]
    norm_num
  · rw [ledgerOldSign, parity, pow_add, heven, odd]
    norm_num

/-- Read the four ledger signs in the ordinary sign-change and parity form
used by the mixed phase-cell adapter. -/
theorem original_ledger_phase_signs {k : ℕ} {g : Gap}
    (signs : originalLedgerSign k g.n g.a (ledgerOldSign g.rank) ∧
      originalLedgerSign k g.n g.b (-(ledgerOldSign g.rank)) ∧
      originalLedgerSign k (g.n+1) g.a (-(ledgerOldSign g.rank)) ∧
      originalLedgerSign k (g.n+1) g.b (-(ledgerOldSign g.rank))) :
    (enumerator g.n k).divX.eval (-(g.a.value:ℝ)) *
      (enumerator g.n k).divX.eval (-(g.b.value:ℝ)) < 0 ∧
    0 < (-1:ℝ)^g.rank * (enumerator (g.n+1) k).divX.eval (-(g.a.value:ℝ)) ∧
    0 < (-1:ℝ)^g.rank * (enumerator (g.n+1) k).divX.eval (-(g.b.value:ℝ)) := by
  rcases signs with ⟨ha, hb, hsa, hsb⟩
  unfold originalLedgerSign at ha hb hsa hsb
  rw [cast_neg_ledgerOldSign] at hsa hsb
  refine ⟨?_, hsa, hsb⟩
  by_cases h : g.rank % 2 = 1
  · simp only [ledgerOldSign, if_pos h, Int.cast_one, Int.cast_neg,
      one_mul, neg_one_mul, neg_pos] at ha hb
    exact mul_neg_of_pos_of_neg ha hb
  · simp only [ledgerOldSign, if_neg h, neg_neg, Int.cast_one, Int.cast_neg,
      one_mul, neg_one_mul, neg_pos] at ha hb
    exact mul_neg_of_neg_of_pos ha hb

#print axioms original_ledger_sign_of_check
#print axioms original_ledger_gap_of_check
#print axioms original_ledger_phase_signs
end RepositoryQuotientAudit
