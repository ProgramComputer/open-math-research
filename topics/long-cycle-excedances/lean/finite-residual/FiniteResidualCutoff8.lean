import ActiveHalfAxis
import ShortInsertion
import FiniteResidualDataK8

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit.FiniteResidualCutoff8
open LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances.FiniteSigns
open FiniteResidualDataK8

private def weight : List ℕ := [1, 120, 1191, 2416, 1191, 120, 1]

private theorem weight_eq : exactListRead weight = compactCycleWeight 8 := by
  have h : descentCoeffs 7 = weight.map Int.ofNat := by decide +kernel
  funext i
  simp only [compactCycleWeight, exactListRead, show (8:ℕ)-1=7 from rfl, h, List.getElem?_map]
  cases weight[i]? <;> simp

private theorem insertion_checks : ∀ m : Fin 24, ∀ i : Fin 31,
    exactListRead (row (8+m.val+1)) i.val =
      shortExactStep 8 (8+m.val) (exactListRead weight) (row (8+m.val))
        (row (8+m.val+1-8)) i.val := by decide +kernel

private theorem known_row {n : ℕ} (h₀ : 8≤n) (h₁ : n≤32) (hl : (row n).length≤31) :
    ofCoeffs ((row n).map Int.ofNat)=(enumerator n 8).divX := by
  apply ofCoeffs_eq_original_of_reads (by decide) h₀ (by omega) (row n) hl
  apply exactListTable_reads (k:=8) (limit:=32) (by decide) row
  · intro m hm i _
    simp [row,hm,exactListRead]
  · intro i _
    rw [←weight_eq]
    rfl
  · intro m hm hM i hi
    have hc := insertion_checks ⟨m-8,by omega⟩ ⟨i,hi⟩
    have he : 8+(m-8)=m := by omega
    simpa only [he,shortExactStep_eq 8 _ (exactListRead weight)
      (fun j hj => by rw [weight_eq]; exact compactCycleWeight_support 8 j (by decide) hj),weight_eq] using hc
  · exact h₁


theorem original_pair_16 :
    StrictNegativeInterlacing (enumerator 16 8).divX (enumerator 17 8).divX (16-2) ∧
    WeakRealInterlacing (enumerator 16 8) (enumerator 17 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤16)
    (row 16) (row 17) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape16 shape17 windows16
    length16_ok windows16_ok join16_ok 0 16
  exact fun ho => False.elim ((by decide : ¬ Odd ((16:ℕ)-2)) ho)

#print axioms original_pair_16


theorem original_pair_17 :
    StrictNegativeInterlacing (enumerator 17 8).divX (enumerator 18 8).divX (17-2) ∧
    WeakRealInterlacing (enumerator 17 8) (enumerator 18 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤17)
    (row 17) (row 18) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape17 shape18 windows17
    length17_ok windows17_ok join17_ok 0 17
  exact fun _ => center17_ok

#print axioms original_pair_17


theorem original_pair_18 :
    StrictNegativeInterlacing (enumerator 18 8).divX (enumerator 19 8).divX (18-2) ∧
    WeakRealInterlacing (enumerator 18 8) (enumerator 19 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤18)
    (row 18) (row 19) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape18 shape19 windows18
    length18_ok windows18_ok join18_ok 0 18
  exact fun ho => False.elim ((by decide : ¬ Odd ((18:ℕ)-2)) ho)

#print axioms original_pair_18


theorem original_pair_19 :
    StrictNegativeInterlacing (enumerator 19 8).divX (enumerator 20 8).divX (19-2) ∧
    WeakRealInterlacing (enumerator 19 8) (enumerator 20 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤19)
    (row 19) (row 20) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape19 shape20 windows19
    length19_ok windows19_ok join19_ok 0 19
  exact fun _ => center19_ok

#print axioms original_pair_19


theorem original_pair_20 :
    StrictNegativeInterlacing (enumerator 20 8).divX (enumerator 21 8).divX (20-2) ∧
    WeakRealInterlacing (enumerator 20 8) (enumerator 21 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤20)
    (row 20) (row 21) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape20 shape21 windows20
    length20_ok windows20_ok join20_ok 0 20
  exact fun ho => False.elim ((by decide : ¬ Odd ((20:ℕ)-2)) ho)

#print axioms original_pair_20


theorem original_pair_21 :
    StrictNegativeInterlacing (enumerator 21 8).divX (enumerator 22 8).divX (21-2) ∧
    WeakRealInterlacing (enumerator 21 8) (enumerator 22 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤21)
    (row 21) (row 22) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape21 shape22 windows21
    length21_ok windows21_ok join21_ok 0 21
  exact fun _ => center21_ok

#print axioms original_pair_21


theorem original_pair_22 :
    StrictNegativeInterlacing (enumerator 22 8).divX (enumerator 23 8).divX (22-2) ∧
    WeakRealInterlacing (enumerator 22 8) (enumerator 23 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤22)
    (row 22) (row 23) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape22 shape23 windows22
    length22_ok windows22_ok join22_ok 0 22
  exact fun ho => False.elim ((by decide : ¬ Odd ((22:ℕ)-2)) ho)

#print axioms original_pair_22


theorem original_pair_23 :
    StrictNegativeInterlacing (enumerator 23 8).divX (enumerator 24 8).divX (23-2) ∧
    WeakRealInterlacing (enumerator 23 8) (enumerator 24 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤23)
    (row 23) (row 24) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape23 shape24 windows23
    length23_ok windows23_ok join23_ok 0 23
  exact fun _ => center23_ok

#print axioms original_pair_23


theorem original_pair_24 :
    StrictNegativeInterlacing (enumerator 24 8).divX (enumerator 25 8).divX (24-2) ∧
    WeakRealInterlacing (enumerator 24 8) (enumerator 25 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤24)
    (row 24) (row 25) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape24 shape25 windows24
    length24_ok windows24_ok join24_ok 0 24
  exact fun ho => False.elim ((by decide : ¬ Odd ((24:ℕ)-2)) ho)

#print axioms original_pair_24


theorem original_pair_25 :
    StrictNegativeInterlacing (enumerator 25 8).divX (enumerator 26 8).divX (25-2) ∧
    WeakRealInterlacing (enumerator 25 8) (enumerator 26 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤25)
    (row 25) (row 26) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape25 shape26 windows25
    length25_ok windows25_ok join25_ok 0 25
  exact fun _ => center25_ok

#print axioms original_pair_25


theorem original_pair_26 :
    StrictNegativeInterlacing (enumerator 26 8).divX (enumerator 27 8).divX (26-2) ∧
    WeakRealInterlacing (enumerator 26 8) (enumerator 27 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤26)
    (row 26) (row 27) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape26 shape27 windows26
    length26_ok windows26_ok join26_ok 0 26
  exact fun ho => False.elim ((by decide : ¬ Odd ((26:ℕ)-2)) ho)

#print axioms original_pair_26


theorem original_pair_27 :
    StrictNegativeInterlacing (enumerator 27 8).divX (enumerator 28 8).divX (27-2) ∧
    WeakRealInterlacing (enumerator 27 8) (enumerator 28 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤27)
    (row 27) (row 28) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape27 shape28 windows27
    length27_ok windows27_ok join27_ok 0 27
  exact fun _ => center27_ok

#print axioms original_pair_27


theorem original_pair_28 :
    StrictNegativeInterlacing (enumerator 28 8).divX (enumerator 29 8).divX (28-2) ∧
    WeakRealInterlacing (enumerator 28 8) (enumerator 29 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤28)
    (row 28) (row 29) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape28 shape29 windows28
    length28_ok windows28_ok join28_ok 0 28
  exact fun ho => False.elim ((by decide : ¬ Odd ((28:ℕ)-2)) ho)

#print axioms original_pair_28


theorem original_pair_29 :
    StrictNegativeInterlacing (enumerator 29 8).divX (enumerator 30 8).divX (29-2) ∧
    WeakRealInterlacing (enumerator 29 8) (enumerator 30 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤29)
    (row 29) (row 30) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape29 shape30 windows29
    length29_ok windows29_ok join29_ok 0 29
  exact fun _ => center29_ok

#print axioms original_pair_29


theorem original_pair_30 :
    StrictNegativeInterlacing (enumerator 30 8).divX (enumerator 31 8).divX (30-2) ∧
    WeakRealInterlacing (enumerator 30 8) (enumerator 31 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤30)
    (row 30) (row 31) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape30 shape31 windows30
    length30_ok windows30_ok join30_ok 0 30
  exact fun ho => False.elim ((by decide : ¬ Odd ((30:ℕ)-2)) ho)

#print axioms original_pair_30


theorem original_pair_31 :
    StrictNegativeInterlacing (enumerator 31 8).divX (enumerator 32 8).divX (31-2) ∧
    WeakRealInterlacing (enumerator 31 8) (enumerator 32 8) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤8) (by decide : 8≤31)
    (row 31) (row 32) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape31 shape32 windows31
    length31_ok windows31_ok join31_ok 0 31
  exact fun _ => center31_ok

#print axioms original_pair_31

end RepositoryQuotientAudit.FiniteResidualCutoff8
