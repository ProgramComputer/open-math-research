import FinitePrefixExterior
import TwoCycleOriginalDeterminant
import PointedMiddleInterlacing
import ExactInsertionTable
import FiniteTwoCycleDataK65

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit.FiniteTwoCycleCutoff65
open LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances FinitePrefix FiniteSigns TruncatedRows
open FiniteTwoCycleDataK65

private theorem seed_checked : ∀ i : Fin 8,
    exactListRead (row 65) i.val = compactCycleWeight 65 i.val := by decide +kernel

private theorem recurrence_checked : ∀ m : Fin 129, ∀ i : Fin 8,
    exactListRead (row (65+m.val+1)) i.val =
      exactListStep 65 (65+m.val) (exactListRead (row 65))
        (row (65+m.val)) (row (65+m.val+1-65)) i.val := by decide +kernel

private theorem known_prefix {n : ℕ} (hn : n ≤ 194) {i : ℕ} (hi : i < 8) :
    exactListRead (row n) i = originalReducedCount n 65 i := by
  apply exactListTable_reads (width:=8) (limit:=194) (by decide) row
  · intro m hm j _
    simp [row,hm,exactListRead]
  · exact fun j hj => seed_checked ⟨j,hj⟩
  · intro m hm hM j hj
    have h := recurrence_checked ⟨m-65,by omega⟩ ⟨j,hj⟩
    have he : 65+(m-65)=m := by omega
    simp only [he] at h
    rw [h,exactListStep_eq,exactListStep_eq]
    cases j with
    | zero => rfl
    | succ j =>
      simp only [positiveStep]
      congr 2
      apply Finset.sum_congr rfl
      intro t ht
      rw [seed_checked ⟨t,by have := Finset.mem_range.mp ht; omega⟩]
  · exact hn
  · exact hi

private theorem known_original_prefix {n : ℕ} (hn : n ≤ 194)
    (hl : (row n).length ≤ 8) (i : ℕ) (hi : i < (row n).length) :
    (coefficient (row n) i:ℝ) = (canonicalReducedRow n 65).coeff i := by
  change (exactListRead (row n) i:ℝ) = (canonicalReducedRow n 65).coeff i
  rw [known_prefix hn (by omega),originalReducedCount_eq]

theorem original_pair_192 :
    StrictNegativeInterlacing (enumerator 192 65).divX (enumerator 193 65).divX (192-2) ∧
    WeakRealInterlacing (enumerator 192 65) (enumerator 193 65) := by
  apply original_interlacing_from_pointed_middle (by decide : 144≤192)
    (by decide : 2≤65) (by decide : 65≤192)
  · intro θ hsin hcos hband
    exact (by norm_num : (0:ℝ)<1/12).trans (two_cycle_original_determinant
      (by decide : 192≤192) (by decide : 2≤65) (by decide) (by decide) hsin hcos hband)
  · apply exterior_from_prefix_windows (seamBits:=56) (by decide : 144≤192) (by decide : 2≤65)
      (finite_two_cycle_front_rank (by decide : 192≤192) (by decide) : uniformJoinRank 192 = 4)
      (by decide) (row 192) (row 193)
      (known_original_prefix (n:=192) (by decide) (by decide))
      (known_original_prefix (n:=193) (by decide) (by decide))
      (fun i => (bounds192 i).1) (fun i => (bounds192 i).2.1) (fun i => (bounds192 i).2.2)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact fun i => (sign192 i).1
    · exact fun i => (sign192 i).2.1
    · exact fun i => (sign192 i).2.2

#print axioms original_pair_192

theorem original_pair_193 :
    StrictNegativeInterlacing (enumerator 193 65).divX (enumerator 194 65).divX (193-2) ∧
    WeakRealInterlacing (enumerator 193 65) (enumerator 194 65) := by
  apply original_interlacing_from_pointed_middle (by decide : 144≤193)
    (by decide : 2≤65) (by decide : 65≤193)
  · intro θ hsin hcos hband
    exact (by norm_num : (0:ℝ)<1/12).trans (two_cycle_original_determinant
      (by decide : 192≤193) (by decide : 2≤65) (by decide) (by decide) hsin hcos hband)
  · apply exterior_from_prefix_windows (seamBits:=56) (by decide : 144≤193) (by decide : 2≤65)
      (finite_two_cycle_front_rank (by decide : 192≤193) (by decide) : uniformJoinRank 193 = 4)
      (by decide) (row 193) (row 194)
      (known_original_prefix (n:=193) (by decide) (by decide))
      (known_original_prefix (n:=194) (by decide) (by decide))
      (fun i => (bounds193 i).1) (fun i => (bounds193 i).2.1) (fun i => (bounds193 i).2.2)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact fun i => (sign193 i).1
    · exact fun i => (sign193 i).2.1
    · exact fun i => (sign193 i).2.2

#print axioms original_pair_193

end RepositoryQuotientAudit.FiniteTwoCycleCutoff65
