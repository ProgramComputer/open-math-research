import FiniteResidualCutoff8
import FiniteResidualCutoff9
import FiniteResidualCutoff10
import FiniteResidualCutoff11
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite

def finiteResidualOldSizes (k : ℕ) : List ℕ :=
  match k with
  | 8 => [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
  | 9 => [18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31]
  | 10 => [20, 23, 24, 25, 26, 27, 31, 32, 33, 34]
  | 11 => [26, 27, 34]
  | _ => []

theorem original_short_finite_residual {n k : ℕ} (hk : 8 ≤ k) (hK : k ≤ 11)
    (h : n ∈ finiteResidualOldSizes k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  interval_cases k
  · have hs : 16 ≤ n ∧ n ≤ 31 := by
      simp [finiteResidualOldSizes] at h
      omega
    obtain ⟨hlo,hhi⟩ := hs
    interval_cases n
    · exact FiniteResidualCutoff8.original_pair_16
    · exact FiniteResidualCutoff8.original_pair_17
    · exact FiniteResidualCutoff8.original_pair_18
    · exact FiniteResidualCutoff8.original_pair_19
    · exact FiniteResidualCutoff8.original_pair_20
    · exact FiniteResidualCutoff8.original_pair_21
    · exact FiniteResidualCutoff8.original_pair_22
    · exact FiniteResidualCutoff8.original_pair_23
    · exact FiniteResidualCutoff8.original_pair_24
    · exact FiniteResidualCutoff8.original_pair_25
    · exact FiniteResidualCutoff8.original_pair_26
    · exact FiniteResidualCutoff8.original_pair_27
    · exact FiniteResidualCutoff8.original_pair_28
    · exact FiniteResidualCutoff8.original_pair_29
    · exact FiniteResidualCutoff8.original_pair_30
    · exact FiniteResidualCutoff8.original_pair_31
  · have hs : 18 ≤ n ∧ n ≤ 31 := by
      simp [finiteResidualOldSizes] at h
      omega
    obtain ⟨hlo,hhi⟩ := hs
    interval_cases n
    · exact FiniteResidualCutoff9.original_pair_18
    · exact FiniteResidualCutoff9.original_pair_19
    · exact FiniteResidualCutoff9.original_pair_20
    · exact FiniteResidualCutoff9.original_pair_21
    · exact FiniteResidualCutoff9.original_pair_22
    · exact FiniteResidualCutoff9.original_pair_23
    · exact FiniteResidualCutoff9.original_pair_24
    · exact FiniteResidualCutoff9.original_pair_25
    · exact FiniteResidualCutoff9.original_pair_26
    · simp [finiteResidualOldSizes] at h
    · simp [finiteResidualOldSizes] at h
    · simp [finiteResidualOldSizes] at h
    · exact FiniteResidualCutoff9.original_pair_30
    · exact FiniteResidualCutoff9.original_pair_31
  · have hs : 20 ≤ n ∧ n ≤ 34 := by
      simp [finiteResidualOldSizes] at h
      omega
    obtain ⟨hlo,hhi⟩ := hs
    interval_cases n
    · exact FiniteResidualCutoff10.original_pair_20
    · simp [finiteResidualOldSizes] at h
    · simp [finiteResidualOldSizes] at h
    · exact FiniteResidualCutoff10.original_pair_23
    · exact FiniteResidualCutoff10.original_pair_24
    · exact FiniteResidualCutoff10.original_pair_25
    · exact FiniteResidualCutoff10.original_pair_26
    · exact FiniteResidualCutoff10.original_pair_27
    · simp [finiteResidualOldSizes] at h
    · simp [finiteResidualOldSizes] at h
    · simp [finiteResidualOldSizes] at h
    · exact FiniteResidualCutoff10.original_pair_31
    · exact FiniteResidualCutoff10.original_pair_32
    · exact FiniteResidualCutoff10.original_pair_33
    · exact FiniteResidualCutoff10.original_pair_34
  · have hs : 26 ≤ n ∧ n ≤ 34 := by
      simp [finiteResidualOldSizes] at h
      omega
    obtain ⟨hlo,hhi⟩ := hs
    interval_cases n
    · exact FiniteResidualCutoff11.original_pair_26
    · exact FiniteResidualCutoff11.original_pair_27
    · simp [finiteResidualOldSizes] at h
    · simp [finiteResidualOldSizes] at h
    · simp [finiteResidualOldSizes] at h
    · simp [finiteResidualOldSizes] at h
    · simp [finiteResidualOldSizes] at h
    · simp [finiteResidualOldSizes] at h
    · exact FiniteResidualCutoff11.original_pair_34

#print axioms original_short_finite_residual
end RepositoryQuotientAudit
