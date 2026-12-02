import ActiveHalfAxis
import ShortInsertion
import ActiveCutoffNineData

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit.ActiveCutoffNine
open LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances.FiniteSigns
open _root_.ActiveCutoffNine

private def weight : List ℕ := [1, 247, 4293, 15619, 15619, 4293, 247, 1]
private theorem weight_eq : exactListRead weight = compactCycleWeight 9 := by
  have h : descentCoeffs 8 = weight.map Int.ofNat := by decide +kernel
  funext i
  simp only [compactCycleWeight, exactListRead, show (9:ℕ)-1=8 from rfl, h, List.getElem?_map]
  cases weight[i]? <;> simp

private theorem insertion_checks : ∀ m : Fin 29, ∀ i : Fin 37,
    exactListRead (row (9+m.val+1)) i.val =
      shortExactStep 9 (9+m.val) (exactListRead weight) (row (9+m.val)) (row (9+m.val+1-9)) i.val := by decide +kernel

private theorem known_row {n : ℕ} (h₀ : 9≤n) (h₁ : n≤38) (hl : (row n).length≤37) :
    ofCoeffs ((row n).map Int.ofNat)=(enumerator n 9).divX := by
  apply ofCoeffs_eq_original_of_reads (by decide) h₀ (by omega) (row n) hl
  apply exactListTable_reads (k:=9) (limit:=38) (by decide) row
  · intro m hm i _
    simp [row,hm,exactListRead]
  · intro i _
    rw [←weight_eq]
    rfl
  · intro m hm hM i hi
    have hc := insertion_checks ⟨m-9,by omega⟩ ⟨i,hi⟩
    have he : 9+(m-9)=m := by omega
    simpa only [he,shortExactStep_eq 9 _ (exactListRead weight)
      (fun j hj => by rw [weight_eq]; exact compactCycleWeight_support 9 j (by decide) hj),weight_eq] using hc
  · exact h₁

theorem original_cutoff_nine_36 :
    StrictNegativeInterlacing (enumerator 36 9).divX (enumerator 37 9).divX (36-2) ∧
    WeakRealInterlacing (enumerator 36 9) (enumerator 37 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤36)
    (row 36) (row 37) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape36 shape37 windows36
    length36_OK windows36_OK join36_OK 0 1
  exact fun ho => False.elim ((by decide : ¬ Odd ((36:ℕ)-2)) ho)

theorem original_cutoff_nine_37 :
    StrictNegativeInterlacing (enumerator 37 9).divX (enumerator 38 9).divX (37-2) ∧
    WeakRealInterlacing (enumerator 37 9) (enumerator 38 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤37)
    (row 37) (row 38) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape37 shape38 windows37
    length37_OK windows37_OK join37_OK 9 28
  exact fun _ => center37_OK

#print axioms original_cutoff_nine_36
#print axioms original_cutoff_nine_37
end RepositoryQuotientAudit.ActiveCutoffNine
