import LadderMarkCoefficients
import Mathlib.Order.Interval.Finset.Nat

namespace LadderMark

def rowD {R : Type*} [CommSemiring R] (t : R) : ℕ → Stage → ℕ → R
  | 0, dst, d => ((startWeights dst).map fun w =>
      if d = 1 - w.1 then t ^ w.2 else 0).sum
  | n + 1, dst, d => (stages.map fun src =>
      ((stepWeights src dst).map fun w =>
        if 3 - w.1 ≤ d then t ^ w.2 * rowD t n src (d - (3 - w.1)) else 0).sum).sum

def markedD {R : Type*} [CommSemiring R] (t : R) (n d : ℕ) : R :=
  (stages.map fun s =>
    ((finishWeights s).map fun w => t ^ w.2 * rowD t n s d).sum).sum

private theorem sum_map_congr {ι R : Type*} [Add R] [Zero R]
    (l : List ι) (f g : ι → R) (h : ∀ i ∈ l, f i = g i) :
    (l.map f).sum = (l.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

private theorem sum_map_eq_zero {ι R : Type*} [AddMonoid R]
    (l : List ι) (f : ι → R) (h : ∀ i ∈ l, f i = 0) : (l.map f).sum = 0 := by
  rw [sum_map_congr l f (fun _ => 0) h]
  simp

theorem rowC_eq_zero_of_gt {R : Type*} [CommSemiring R] (t : R) (n : ℕ) (s : Stage)
    (k : ℕ) (h : 3*n+1 < k) : rowC t n s k = 0 := by
  induction n generalizing s k with
  | zero =>
    rw [rowC]
    apply sum_map_eq_zero
    intro w hw
    exact if_neg (by have hw' := start_red_le s hw; omega)
  | succ n ih =>
    rw [rowC]
    apply sum_map_eq_zero
    intro src _
    apply sum_map_eq_zero
    intro w hw
    split
    · rw [ih src (k-w.1) (by have hw' := step_red_le src s hw; omega), mul_zero]
    · rfl

/-- Deficiency indexes a coefficient by the number of board edges not in
the mark. One transition gains three board edges and at most three marked edges. -/
theorem rowD_eq_rowC {R : Type*} [CommSemiring R] (t : R) (n : ℕ) (s : Stage) (d : ℕ) :
    rowD t n s d = if d ≤ 3*n+1 then rowC t n s (3*n+1-d) else 0 := by
  induction n generalizing s d with
  | zero =>
    by_cases hd : d ≤ 1
    · simp only [Nat.zero_mul, Nat.zero_add, if_pos hd, rowD, rowC]
      apply sum_map_congr
      intro w hw
      have hw' := start_red_le s hw
      have h : (d = 1-w.1) ↔ (1-d = w.1) := by omega
      simp only [h]
    · simp only [Nat.zero_mul, Nat.zero_add, if_neg hd, rowD]
      apply sum_map_eq_zero
      intro w _
      exact if_neg (by omega)
  | succ n ih =>
    by_cases hd : d ≤ 3*(n+1)+1
    · rw [if_pos hd, rowD, rowC]
      apply sum_map_congr
      intro src _
      apply sum_map_congr
      intro w hw
      have hw' := step_red_le src s hw
      rw [ih]
      by_cases hq : 3-w.1 ≤ d
      · rw [if_pos hq]
        by_cases he : d-(3-w.1) ≤ 3*n+1
        · rw [if_pos he, if_pos (by omega : w.1 ≤ 3*(n+1)+1-d)]
          congr 2 <;> omega
        · rw [if_neg he, if_neg (by omega : ¬w.1 ≤ 3*(n+1)+1-d), mul_zero]
      · rw [if_neg hq, if_pos (by omega : w.1 ≤ 3*(n+1)+1-d)]
        rw [rowC_eq_zero_of_gt t n src _ (by omega), mul_zero]
    · rw [if_neg hd, rowD]
      apply sum_map_eq_zero
      intro src _
      apply sum_map_eq_zero
      intro w _
      rw [if_pos (by omega : 3 - w.1 ≤ d), ih,
        if_neg (by omega : ¬d - (3 - w.1) ≤ 3*n+1), mul_zero]

theorem markedD_eq_markedC {R : Type*} [CommSemiring R] (t : R)
    (n d : ℕ) (hd : d ≤ 3*n+1) : markedD t n d = markedC t n (3*n+1-d) := by
  simp only [markedD, markedC, rowD_eq_rowC, if_pos hd]

theorem marked_tail_eq_deficiency {R : Type*} [CommSemiring R] (t : R)
    (s n : ℕ) :
    ∑ k ∈ Finset.Ioc s (3*n+1), markedC t n k =
      ∑ d ∈ Finset.range (3*n+1-s), markedD t n d := by
  classical
  refine Finset.sum_bij (fun k _ => 3*n+1-k) ?_ ?_ ?_ ?_
  · intro k hk
    have hm := Finset.mem_Ioc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k hk j hj h
    have hk' := Finset.mem_Ioc.mp hk
    have hj' := Finset.mem_Ioc.mp hj
    omega
  · intro d hd
    have hd' := Finset.mem_range.mp hd
    exact ⟨3*n+1-d, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    have hk' := (Finset.mem_Ioc.mp hk).2
    rw [markedD_eq_markedC _ _ _ (by omega)]
    congr 1 <;> omega

end LadderMark
