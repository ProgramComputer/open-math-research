import ActiveHalfAxis
import ShortInsertion
import FiniteResidualDataK9

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit.FiniteResidualCutoff9
open LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances.FiniteSigns
open FiniteResidualDataK9

private def weight : List ℕ := [1, 247, 4293, 15619, 15619, 4293, 247, 1]

private theorem weight_eq : exactListRead weight = compactCycleWeight 9 := by
  have h : descentCoeffs 8 = weight.map Int.ofNat := by decide +kernel
  funext i
  simp only [compactCycleWeight, exactListRead, show (9:ℕ)-1=8 from rfl, h, List.getElem?_map]
  cases weight[i]? <;> simp

private theorem insertion_checks : ∀ m : Fin 23, ∀ i : Fin 31,
    exactListRead (row (9+m.val+1)) i.val =
      shortExactStep 9 (9+m.val) (exactListRead weight) (row (9+m.val))
        (row (9+m.val+1-9)) i.val := by decide +kernel

private theorem known_row {n : ℕ} (h₀ : 9≤n) (h₁ : n≤32) (hl : (row n).length≤31) :
    ofCoeffs ((row n).map Int.ofNat)=(enumerator n 9).divX := by
  apply ofCoeffs_eq_original_of_reads (by decide) h₀ (by omega) (row n) hl
  apply exactListTable_reads (k:=9) (limit:=32) (by decide) row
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


theorem original_pair_18 :
    StrictNegativeInterlacing (enumerator 18 9).divX (enumerator 19 9).divX (18-2) ∧
    WeakRealInterlacing (enumerator 18 9) (enumerator 19 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤18)
    (row 18) (row 19) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape18 shape19 windows18
    length18_ok windows18_ok join18_ok 0 18
  exact fun ho => False.elim ((by decide : ¬ Odd ((18:ℕ)-2)) ho)

#print axioms original_pair_18


theorem original_pair_19 :
    StrictNegativeInterlacing (enumerator 19 9).divX (enumerator 20 9).divX (19-2) ∧
    WeakRealInterlacing (enumerator 19 9) (enumerator 20 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤19)
    (row 19) (row 20) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape19 shape20 windows19
    length19_ok windows19_ok join19_ok 0 19
  exact fun _ => center19_ok

#print axioms original_pair_19


theorem original_pair_20 :
    StrictNegativeInterlacing (enumerator 20 9).divX (enumerator 21 9).divX (20-2) ∧
    WeakRealInterlacing (enumerator 20 9) (enumerator 21 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤20)
    (row 20) (row 21) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape20 shape21 windows20
    length20_ok windows20_ok join20_ok 0 20
  exact fun ho => False.elim ((by decide : ¬ Odd ((20:ℕ)-2)) ho)

#print axioms original_pair_20


theorem original_pair_21 :
    StrictNegativeInterlacing (enumerator 21 9).divX (enumerator 22 9).divX (21-2) ∧
    WeakRealInterlacing (enumerator 21 9) (enumerator 22 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤21)
    (row 21) (row 22) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape21 shape22 windows21
    length21_ok windows21_ok join21_ok 0 21
  exact fun _ => center21_ok

#print axioms original_pair_21


theorem original_pair_22 :
    StrictNegativeInterlacing (enumerator 22 9).divX (enumerator 23 9).divX (22-2) ∧
    WeakRealInterlacing (enumerator 22 9) (enumerator 23 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤22)
    (row 22) (row 23) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape22 shape23 windows22
    length22_ok windows22_ok join22_ok 0 22
  exact fun ho => False.elim ((by decide : ¬ Odd ((22:ℕ)-2)) ho)

#print axioms original_pair_22


theorem original_pair_23 :
    StrictNegativeInterlacing (enumerator 23 9).divX (enumerator 24 9).divX (23-2) ∧
    WeakRealInterlacing (enumerator 23 9) (enumerator 24 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤23)
    (row 23) (row 24) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape23 shape24 windows23
    length23_ok windows23_ok join23_ok 0 23
  exact fun _ => center23_ok

#print axioms original_pair_23


theorem original_pair_24 :
    StrictNegativeInterlacing (enumerator 24 9).divX (enumerator 25 9).divX (24-2) ∧
    WeakRealInterlacing (enumerator 24 9) (enumerator 25 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤24)
    (row 24) (row 25) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape24 shape25 windows24
    length24_ok windows24_ok join24_ok 0 24
  exact fun ho => False.elim ((by decide : ¬ Odd ((24:ℕ)-2)) ho)

#print axioms original_pair_24


theorem original_pair_25 :
    StrictNegativeInterlacing (enumerator 25 9).divX (enumerator 26 9).divX (25-2) ∧
    WeakRealInterlacing (enumerator 25 9) (enumerator 26 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤25)
    (row 25) (row 26) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape25 shape26 windows25
    length25_ok windows25_ok join25_ok 0 25
  exact fun _ => center25_ok

#print axioms original_pair_25


theorem original_pair_26 :
    StrictNegativeInterlacing (enumerator 26 9).divX (enumerator 27 9).divX (26-2) ∧
    WeakRealInterlacing (enumerator 26 9) (enumerator 27 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤26)
    (row 26) (row 27) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape26 shape27 windows26
    length26_ok windows26_ok join26_ok 0 26
  exact fun ho => False.elim ((by decide : ¬ Odd ((26:ℕ)-2)) ho)

#print axioms original_pair_26


theorem original_pair_30 :
    StrictNegativeInterlacing (enumerator 30 9).divX (enumerator 31 9).divX (30-2) ∧
    WeakRealInterlacing (enumerator 30 9) (enumerator 31 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤30)
    (row 30) (row 31) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape30 shape31 windows30
    length30_ok windows30_ok join30_ok 0 30
  exact fun ho => False.elim ((by decide : ¬ Odd ((30:ℕ)-2)) ho)

#print axioms original_pair_30


theorem original_pair_31 :
    StrictNegativeInterlacing (enumerator 31 9).divX (enumerator 32 9).divX (31-2) ∧
    WeakRealInterlacing (enumerator 31 9) (enumerator 32 9) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤9) (by decide : 9≤31)
    (row 31) (row 32) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape31 shape32 windows31
    length31_ok windows31_ok join31_ok 0 31
  exact fun _ => center31_ok

#print axioms original_pair_31

end RepositoryQuotientAudit.FiniteResidualCutoff9
