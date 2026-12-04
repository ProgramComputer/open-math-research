import OriginalLongCycleExcedanceStatement
import LongCycleBounds.FixedThreeAllSizes
import LongCycleBounds.FixedFourAllSizes
import LongCycleBounds.FiveCutoffVerified
import LongCycleBounds.SixCutoffVerified
import LongCycleBounds.SevenCutoffAllSizes
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite LongCycleBounds.Band Polynomial

private theorem divX_of_factor {p q : ℝ[X]} (h : p = X * q) : p.divX = q := by
  ext i
  simp only [coeff_divX,h,coeff_X_mul]

private theorem literal_consecutive_of_original_factors {n k : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (h : ∃ p q : ℝ[X], enumerator n k = X * p ∧ enumerator (n+1) k = X * q ∧
      StrictNegativeInterlacing p q (n-2)) : LiteralCycleLengthStatement.consecutive n k := by
  obtain ⟨p,q,hp,hq,hs⟩ := h
  apply LiteralCycleLengthStatement.consecutive_of_strict hk hn
  rwa [divX_of_factor hp,divX_of_factor hq]

private theorem original_consecutive_three {n : ℕ} (hn : 3 ≤ n) :
    LiteralCycleLengthStatement.consecutive n 3 := by
  have h := LongCycleBounds.fixed_three_all_sizes (n:=n+1) (by omega)
  apply literal_consecutive_of_original_factors (by decide) (by omega)
  refine ⟨_,_,actual_general_cycle_row (by decide) (by omega),
    actual_general_cycle_row (by decide) (by omega),?_⟩
  simpa only [Nat.add_sub_cancel,show n+1-3=n-2 by omega] using h.1

private theorem original_consecutive_four {n : ℕ} (hn : 4 ≤ n) :
    LiteralCycleLengthStatement.consecutive n 4 := by
  have h := LongCycleBounds.fixed_four_all_sizes (n:=n+1) (by omega)
  apply literal_consecutive_of_original_factors (by decide) (by omega)
  refine ⟨_,_,actual_general_cycle_row (by decide) (by omega),
    actual_general_cycle_row (by decide) (by omega),?_⟩
  simpa only [Nat.add_sub_cancel,show n+1-3=n-2 by omega] using h.1

private theorem original_consecutive_five {n : ℕ} (hn : 5 ≤ n) :
    LiteralCycleLengthStatement.consecutive n 5 := by
  have h := LongCycleBounds.FiveCutoff.all_sizes (n:=n+1) (by omega)
  apply literal_consecutive_of_original_factors (by decide) (by omega)
  simpa only [Nat.add_sub_cancel,show n+1-3=n-2 by omega] using h.1

private theorem original_consecutive_six {n : ℕ} (hn : 6 ≤ n) :
    LiteralCycleLengthStatement.consecutive n 6 := by
  have h := LongCycleBounds.SixCutoff.all_sizes (n:=n+1) (by omega)
  apply literal_consecutive_of_original_factors (by decide) (by omega)
  simpa only [Nat.add_sub_cancel,show n+1-3=n-2 by omega] using h.1

private theorem original_consecutive_seven {n : ℕ} (hn : 7 ≤ n) :
    LiteralCycleLengthStatement.consecutive n 7 := by
  have h := LongCycleBounds.SevenCutoff.all_sizes (n:=n+1) (by omega)
  apply literal_consecutive_of_original_factors (by decide) (by omega)
  simpa only [Nat.add_sub_cancel,show n+1-3=n-2 by omega] using h.1

/-- The audited fixed-cutoff proofs supply three through seven. The stated
original conjecture then follows from the literal range beginning at eight. -/
theorem original_long_cycle_excedance_conjecture_of_at_least_eight
    (above : ∀ k n : ℕ, 8 ≤ k → k ≤ n → LiteralCycleLengthStatement.consecutive n k) :
    OriginalLongCycleExcedanceConjecture := by
  intro k n hk hn
  by_cases h : 8 ≤ k
  · exact above k n h hn
  have hK : k ≤ 7 := by omega
  interval_cases k
  · exact original_consecutive_three hn
  · exact original_consecutive_four hn
  · exact original_consecutive_five hn
  · exact original_consecutive_six hn
  · exact original_consecutive_seven hn

#print OriginalLongCycleExcedanceConjecture
#print axioms original_long_cycle_excedance_conjecture_of_at_least_eight
end RepositoryQuotientAudit
