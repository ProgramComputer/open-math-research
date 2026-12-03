import ActiveHalfAxis
import ShortInsertion
import FiniteResidualDataK10

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit.FiniteResidualCutoff10
open LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances.FiniteSigns
open FiniteResidualDataK10

private def weight : List ℕ := [1, 502, 14608, 88234, 156190, 88234, 14608, 502, 1]

private theorem weight_eq : exactListRead weight = compactCycleWeight 10 := by
  have h : descentCoeffs 9 = weight.map Int.ofNat := by decide +kernel
  funext i
  simp only [compactCycleWeight, exactListRead, show (10:ℕ)-1=9 from rfl, h, List.getElem?_map]
  cases weight[i]? <;> simp

private theorem insertion_checks : ∀ m : Fin 25, ∀ i : Fin 34,
    exactListRead (row (10+m.val+1)) i.val =
      shortExactStep 10 (10+m.val) (exactListRead weight) (row (10+m.val))
        (row (10+m.val+1-10)) i.val := by decide +kernel

private theorem known_row {n : ℕ} (h₀ : 10≤n) (h₁ : n≤35) (hl : (row n).length≤34) :
    ofCoeffs ((row n).map Int.ofNat)=(enumerator n 10).divX := by
  apply ofCoeffs_eq_original_of_reads (by decide) h₀ (by omega) (row n) hl
  apply exactListTable_reads (k:=10) (limit:=35) (by decide) row
  · intro m hm i _
    simp [row,hm,exactListRead]
  · intro i _
    rw [←weight_eq]
    rfl
  · intro m hm hM i hi
    have hc := insertion_checks ⟨m-10,by omega⟩ ⟨i,hi⟩
    have he : 10+(m-10)=m := by omega
    simpa only [he,shortExactStep_eq 10 _ (exactListRead weight)
      (fun j hj => by rw [weight_eq]; exact compactCycleWeight_support 10 j (by decide) hj),weight_eq] using hc
  · exact h₁


theorem original_pair_20 :
    StrictNegativeInterlacing (enumerator 20 10).divX (enumerator 21 10).divX (20-2) ∧
    WeakRealInterlacing (enumerator 20 10) (enumerator 21 10) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤10) (by decide : 10≤20)
    (row 20) (row 21) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape20 shape21 windows20
    length20_ok windows20_ok join20_ok 0 20
  exact fun ho => False.elim ((by decide : ¬ Odd ((20:ℕ)-2)) ho)

#print axioms original_pair_20


theorem original_pair_23 :
    StrictNegativeInterlacing (enumerator 23 10).divX (enumerator 24 10).divX (23-2) ∧
    WeakRealInterlacing (enumerator 23 10) (enumerator 24 10) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤10) (by decide : 10≤23)
    (row 23) (row 24) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape23 shape24 windows23
    length23_ok windows23_ok join23_ok 0 23
  exact fun _ => center23_ok

#print axioms original_pair_23


theorem original_pair_24 :
    StrictNegativeInterlacing (enumerator 24 10).divX (enumerator 25 10).divX (24-2) ∧
    WeakRealInterlacing (enumerator 24 10) (enumerator 25 10) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤10) (by decide : 10≤24)
    (row 24) (row 25) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape24 shape25 windows24
    length24_ok windows24_ok join24_ok 0 24
  exact fun ho => False.elim ((by decide : ¬ Odd ((24:ℕ)-2)) ho)

#print axioms original_pair_24


theorem original_pair_25 :
    StrictNegativeInterlacing (enumerator 25 10).divX (enumerator 26 10).divX (25-2) ∧
    WeakRealInterlacing (enumerator 25 10) (enumerator 26 10) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤10) (by decide : 10≤25)
    (row 25) (row 26) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape25 shape26 windows25
    length25_ok windows25_ok join25_ok 0 25
  exact fun _ => center25_ok

#print axioms original_pair_25


theorem original_pair_26 :
    StrictNegativeInterlacing (enumerator 26 10).divX (enumerator 27 10).divX (26-2) ∧
    WeakRealInterlacing (enumerator 26 10) (enumerator 27 10) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤10) (by decide : 10≤26)
    (row 26) (row 27) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape26 shape27 windows26
    length26_ok windows26_ok join26_ok 0 26
  exact fun ho => False.elim ((by decide : ¬ Odd ((26:ℕ)-2)) ho)

#print axioms original_pair_26


theorem original_pair_27 :
    StrictNegativeInterlacing (enumerator 27 10).divX (enumerator 28 10).divX (27-2) ∧
    WeakRealInterlacing (enumerator 27 10) (enumerator 28 10) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤10) (by decide : 10≤27)
    (row 27) (row 28) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape27 shape28 windows27
    length27_ok windows27_ok join27_ok 0 27
  exact fun _ => center27_ok

#print axioms original_pair_27


theorem original_pair_31 :
    StrictNegativeInterlacing (enumerator 31 10).divX (enumerator 32 10).divX (31-2) ∧
    WeakRealInterlacing (enumerator 31 10) (enumerator 32 10) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤10) (by decide : 10≤31)
    (row 31) (row 32) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape31 shape32 windows31
    length31_ok windows31_ok join31_ok 0 31
  exact fun _ => center31_ok

#print axioms original_pair_31


theorem original_pair_32 :
    StrictNegativeInterlacing (enumerator 32 10).divX (enumerator 33 10).divX (32-2) ∧
    WeakRealInterlacing (enumerator 32 10) (enumerator 33 10) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤10) (by decide : 10≤32)
    (row 32) (row 33) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape32 shape33 windows32
    length32_ok windows32_ok join32_ok 0 32
  exact fun ho => False.elim ((by decide : ¬ Odd ((32:ℕ)-2)) ho)

#print axioms original_pair_32


theorem original_pair_33 :
    StrictNegativeInterlacing (enumerator 33 10).divX (enumerator 34 10).divX (33-2) ∧
    WeakRealInterlacing (enumerator 33 10) (enumerator 34 10) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤10) (by decide : 10≤33)
    (row 33) (row 34) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape33 shape34 windows33
    length33_ok windows33_ok join33_ok 0 33
  exact fun _ => center33_ok

#print axioms original_pair_33


theorem original_pair_34 :
    StrictNegativeInterlacing (enumerator 34 10).divX (enumerator 35 10).divX (34-2) ∧
    WeakRealInterlacing (enumerator 34 10) (enumerator 35 10) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤10) (by decide : 10≤34)
    (row 34) (row 35) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape34 shape35 windows34
    length34_ok windows34_ok join34_ok 0 34
  exact fun ho => False.elim ((by decide : ¬ Odd ((34:ℕ)-2)) ho)

#print axioms original_pair_34

end RepositoryQuotientAudit.FiniteResidualCutoff10
