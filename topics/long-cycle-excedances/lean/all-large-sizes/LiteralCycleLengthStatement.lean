import LongCycleBounds.GeneralCycleQuotient
import LongCycleFinite.Interlacing

set_option autoImplicit false
noncomputable section
namespace LiteralCycleLengthStatement
open Polynomial Finset Function

/-- Every label belongs to a cycle whose least positive period is at least k. -/
def row (n k : ℕ) : ℝ[X] := by
  classical
  exact ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) =>
    ∀ x, k ≤ minimalPeriod (σ : Fin n → Fin n) x),
    X ^ (univ.filter (fun x : Fin n => x.val < (σ x).val)).card

/-- Complete factorizations of the two original rows give a simple zero at
zero and simple negative roots. The two outside roots belong to the next row. -/
def consecutive (n k : ℕ) : Prop :=
  ∃ (old : Fin (n-2) → ℝ) (next : Fin ((n-2)+1) → ℝ) (a b : ℝ),
    a ≠ 0 ∧ b ≠ 0 ∧
    row n k = X * (C a * ∏ i, (X - C (old i))) ∧
    row (n+1) k = X * (C b * ∏ i, (X - C (next i))) ∧
    StrictMono old ∧ StrictMono next ∧
    (∀ i, old i < 0) ∧ (∀ i, next i < 0) ∧
    ∀ i, next i.castSucc < old i ∧ old i < next i.succ

private theorem periods_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∀ x, k ≤ minimalPeriod (σ : Fin n → Fin n) x) ↔ LongCycles.Allowed k σ := by
  constructor
  · intro h x j hj hjk he
    have hp : IsPeriodicPt (σ : Fin n → Fin n) j x := by
      simpa only [IsPeriodicPt, IsFixedPt, σ.iterate_eq_pow] using he
    exact (not_le_of_gt hjk) ((h x).trans (hp.minimalPeriod_le hj))
  · intro h x
    by_contra! hs
    have hp := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
    apply h x _ hp hs
    simpa only [σ.iterate_eq_pow] using
      (iterate_minimalPeriod (f := (σ : Fin n → Fin n)) (x := x))

theorem row_eq_enumerator (n k : ℕ) : row n k = LongCycles.enumerator n k := by
  classical
  unfold row LongCycles.enumerator
  rw [sum_filter]
  apply sum_congr rfl
  intro σ _
  by_cases h : LongCycles.Allowed k σ
  · simp only [if_pos ((periods_iff σ).2 h), if_pos h, LongCycles.excedances, Fin.lt_iff_val_lt_val]
  · simp only [if_neg (mt (periods_iff σ).1 h), if_neg h]

private theorem original_is_X_times_quotient {m k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    LongCycles.enumerator m k = X * (LongCycles.enumerator m k).divX := by
  rw [LongCycleBounds.Band.actual_general_cycle_row hk hm]
  congr 1
  ext i
  simp

/-- Transfer the library's strict quotient statement to the independently
specified permutation sums and explicit linear factors. -/
theorem consecutive_of_strict {n k : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (h : LongCycleFinite.StrictNegativeInterlacing (LongCycles.enumerator n k).divX
      (LongCycles.enumerator (n+1) k).divX (n-2)) : consecutive n k := by
  obtain ⟨r,s,ha,hb,hr,hs,hro,hso,hrn,hsn,hbetween⟩ := h
  refine ⟨r,s,_,_,ha,hb,?_,?_,hro,hso,hrn,hsn,hbetween⟩
  · exact (row_eq_enumerator n k).trans ((original_is_X_times_quotient hk hn).trans
      (congrArg (fun P => X * P) hr))
  · exact (row_eq_enumerator (n+1) k).trans ((original_is_X_times_quotient hk (by omega)).trans
      (congrArg (fun P => X * P) hs))

#print axioms row_eq_enumerator
#print axioms consecutive_of_strict
end LiteralCycleLengthStatement
