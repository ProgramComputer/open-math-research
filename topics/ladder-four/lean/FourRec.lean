import FourTransfer
import FourCert

namespace Four
open scoped BigOperators
open Ladder
noncomputable section

private theorem pair_succ (x : ℝ) (i : Fin 15) (n : ℕ) :
    (∑ j, ev x (orbit i.succ j) * row x n j) =
      ∑ k, ev x (orbit i.castSucc k) * row x (n+1) k := by
  simp only [orbit_succ, row_succ, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem F_shift (x : ℝ) (i : Fin 16) (n : ℕ) :
    F x (n+i.val+1) = ∑ j, ev x (orbit i j) * row x n j := by
  induction i using Fin.induction generalizing n with
  | zero =>
    rw [Fin.val_zero, Nat.add_zero, F_succ]
    have a : ∀ j : Fin 19, ev x (orbit 0 j) =
        if j.val < 2 then 1 else 0 := by
      intro j
      rw [ev_equal (check_orbit_zero j) x]
      split <;> simp [ev]
    simp only [a]
    simp [sum19, add_comm]
  | succ i ih =>
    rw [pair_succ]
    convert ih (n+1) using 2
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega

private theorem F_orbit (x : ℝ) (i : Fin 16) : F x (i.val+1) = ev x (orbitPair i) := by
  simpa only [Nat.zero_add, orbitPair, ev_csum, ev_mul, row_zero] using F_shift x i 0

theorem F_initial (x : ℝ) (i : Fin 15) :
    F x i.val = ev x (initial i) := by
  rw [ev_equal (check_initial i) x]
  split
  · rename_i h
    rw [h, F_zero]
    simp [ev]
  · rename_i h
    convert F_orbit x (⟨i.val-1,by omega⟩ : Fin 16) using 2
    change i.val = i.val - 1 + 1
    omega

theorem recF (x : ℝ) (n : ℕ) :
    F x (n+15) = ∑ i : Fin 15, lag x i * F x (n+(14-i.val)) := by
  cases n with
  | zero =>
    simp only [Nat.zero_add]
    rw [show F x 15 = ev x (orbitPair 14) from F_orbit x 14,
      ev_equal check_base x, ev_csum]
    simp only [ev_mul, lag, ← F_initial]
  | succ n =>
    rw [show n+1+15 = n+(15 : Fin 16).val+1 by rfl, F_shift]
    simp only [ev_equal (check_recurrence _) x, ev_csum, ev_mul,
      Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    congr 1
    rw [← F_shift]
    congr 1
    dsimp [backward]
    omega

end
end Four
