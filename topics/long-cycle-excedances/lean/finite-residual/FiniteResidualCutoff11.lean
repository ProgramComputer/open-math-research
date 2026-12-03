import ActiveHalfAxis
import ShortInsertion
import FiniteResidualDataK11

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit.FiniteResidualCutoff11
open LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances.FiniteSigns
open FiniteResidualDataK11

private def weight : List ℕ := [1, 1013, 47840, 455192, 1310354, 1310354, 455192, 47840, 1013, 1]

private theorem weight_eq : exactListRead weight = compactCycleWeight 11 := by
  have h : descentCoeffs 10 = weight.map Int.ofNat := by decide +kernel
  funext i
  simp only [compactCycleWeight, exactListRead, show (11:ℕ)-1=10 from rfl, h, List.getElem?_map]
  cases weight[i]? <;> simp

private theorem insertion_checks : ∀ m : Fin 24, ∀ i : Fin 34,
    exactListRead (row (11+m.val+1)) i.val =
      shortExactStep 11 (11+m.val) (exactListRead weight) (row (11+m.val))
        (row (11+m.val+1-11)) i.val := by decide +kernel

private theorem known_row {n : ℕ} (h₀ : 11≤n) (h₁ : n≤35) (hl : (row n).length≤34) :
    ofCoeffs ((row n).map Int.ofNat)=(enumerator n 11).divX := by
  apply ofCoeffs_eq_original_of_reads (by decide) h₀ (by omega) (row n) hl
  apply exactListTable_reads (k:=11) (limit:=35) (by decide) row
  · intro m hm i _
    simp [row,hm,exactListRead]
  · intro i _
    rw [←weight_eq]
    rfl
  · intro m hm hM i hi
    have hc := insertion_checks ⟨m-11,by omega⟩ ⟨i,hi⟩
    have he : 11+(m-11)=m := by omega
    simpa only [he,shortExactStep_eq 11 _ (exactListRead weight)
      (fun j hj => by rw [weight_eq]; exact compactCycleWeight_support 11 j (by decide) hj),weight_eq] using hc
  · exact h₁


theorem original_pair_26 :
    StrictNegativeInterlacing (enumerator 26 11).divX (enumerator 27 11).divX (26-2) ∧
    WeakRealInterlacing (enumerator 26 11) (enumerator 27 11) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤11) (by decide : 11≤26)
    (row 26) (row 27) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape26 shape27 windows26
    length26_ok windows26_ok join26_ok 0 26
  exact fun ho => False.elim ((by decide : ¬ Odd ((26:ℕ)-2)) ho)

#print axioms original_pair_26


theorem original_pair_27 :
    StrictNegativeInterlacing (enumerator 27 11).divX (enumerator 28 11).divX (27-2) ∧
    WeakRealInterlacing (enumerator 27 11) (enumerator 28 11) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤11) (by decide : 11≤27)
    (row 27) (row 28) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape27 shape28 windows27
    length27_ok windows27_ok join27_ok 0 27
  exact fun _ => center27_ok

#print axioms original_pair_27


theorem original_pair_34 :
    StrictNegativeInterlacing (enumerator 34 11).divX (enumerator 35 11).divX (34-2) ∧
    WeakRealInterlacing (enumerator 34 11) (enumerator 35 11) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤11) (by decide : 11≤34)
    (row 34) (row 35) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape34 shape35 windows34
    length34_ok windows34_ok join34_ok 0 34
  exact fun ho => False.elim ((by decide : ¬ Odd ((34:ℕ)-2)) ho)

#print axioms original_pair_34

end RepositoryQuotientAudit.FiniteResidualCutoff11
