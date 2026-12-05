import LadderData
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

open Polynomial

namespace Ladder

def bound (n : ℕ) : ℝ :=
  if n = 0 then 2 else if n ≤ 1 then 9 else if n ≤ 3 then 30 else if n ≤ 5 then 65 else 140

theorem bound_pos (n : ℕ) : 0 < bound n := by
  unfold bound
  split_ifs <;> norm_num

theorem bound_mono : Monotone bound := by
  intro m n hmn
  unfold bound
  split_ifs <;> first | omega | norm_num

private def signedEval (W : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  (-1 : ℝ)^n * (W n).eval (-140)

private theorem signedEval_rec {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) :
    signedEval W (n+10) = 279 * signedEval W (n+9) -
      1820 * signedEval W (n+8) -
      2821420 * signedEval W (n+7) +
      10956260 * signedEval W (n+6) +
      354015200 * signedEval W (n+5) -
      743624000 * signedEval W (n+4) -
      55324528000 * signedEval W (n+3) +
      768320000 * signedEval W (n+2) -
      53782400000 * signedEval W n := by
  unfold signedEval
  rw [h.recur n]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, pow_add]
  norm_num
  ring

private def signedDifference (W : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  signedEval W (n+2) - 168 * signedEval W (n+1)

-- Synthetic division at 168 gives positive coefficients for the differences.
private theorem signedDifference_rec {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) :
    signedDifference W (n+10) =
      111 * signedDifference W (n+9) +
      16828 * signedDifference W (n+8) +
      5684 * signedDifference W (n+7) +
      11911172 * signedDifference W (n+6) +
      2355092096 * signedDifference W (n+5) +
      394911848128 * signedDifference W (n+4) +
      66289865957504 * signedDifference W (n+3) +
      11136698249180672 * signedDifference W (n+2) +
      1870965305862352896 * signedDifference W (n+1) +
      314322171331092886528 * signedEval W (n+2) := by
  unfold signedDifference
  change signedEval W (n+2+10) - 168 * signedEval W (n+11) = _
  rw [signedEval_rec h (n+2)]
  ring

private theorem signedEval_pos {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) :
    0 < signedEval W (n+1) ∧ 0 < signedDifference W n := by
  have u0 : signedEval W 0 = 1 := by
    norm_num [signedEval, h.init0, eval_add, eval_sub, eval_mul, eval_pow]
  have u1 : signedEval W 1 = 139 := by
    norm_num [signedEval, h.init1, eval_add, eval_sub, eval_mul, eval_pow]
  have u2 : signedEval W 2 = 37521 := by
    norm_num [signedEval, h.init2, eval_add, eval_sub, eval_mul, eval_pow]
  have u3 : signedEval W 3 = 7413419 := by
    norm_num [signedEval, h.init3, eval_add, eval_sub, eval_mul, eval_pow]
  have u4 : signedEval W 4 = 1618834561 := by
    norm_num [signedEval, h.init4, eval_add, eval_sub, eval_mul, eval_pow]
  have u5 : signedEval W 5 = 334179599459 := by
    norm_num [signedEval, h.init5, eval_add, eval_sub, eval_mul, eval_pow]
  have u6 : signedEval W 6 = 69833012289321 := by
    norm_num [signedEval, h.init6, eval_add, eval_sub, eval_mul, eval_pow]
  have u7 : signedEval W 7 = 14402139012716699 := by
    norm_num [signedEval, h.init7, eval_add, eval_sub, eval_mul, eval_pow]
  have u8 : signedEval W 8 = 2968564941175877681 := by
    norm_num [signedEval, h.init8, eval_add, eval_sub, eval_mul, eval_pow]
  have u9 : signedEval W 9 = 609216330149728351539 := by
    norm_num [signedEval, h.init9, eval_add, eval_sub, eval_mul, eval_pow]
  have u10 : signedEval W 10 = 124815884243174079707641 := by
    have hr := signedEval_rec h 0
    norm_num [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9] at hr
    exact hr
  have u11 : signedEval W 11 = 25521466954492228545024779 := by
    have hr := signedEval_rec h 1
    norm_num [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10] at hr
    exact hr
  induction n using Nat.strong_induction_on
  · rename_i n ih
    by_cases hn : n < 10
    · interval_cases n <;>
        simp only [signedDifference, Nat.reduceAdd, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11] <;>
        norm_num
    · let k := n - 10
      have hk : n = k+10 := by
        dsimp [k]
        omega
      rw [hk]
      have a1 := ih (k+1) (by omega)
      have a2 := ih (k+2) (by omega)
      have a3 := ih (k+3) (by omega)
      have a4 := ih (k+4) (by omega)
      have a5 := ih (k+5) (by omega)
      have a6 := ih (k+6) (by omega)
      have a7 := ih (k+7) (by omega)
      have a8 := ih (k+8) (by omega)
      have a9 := ih (k+9) (by omega)
      refine ⟨?_, ?_⟩
      · have ha := a9.1
        have hd := a9.2
        change 0 < signedEval W (k+11) - 168 * signedEval W (k+10) at hd
        change 0 < signedEval W (k+11)
        linarith only [ha, hd]
      · rw [signedDifference_rec h]
        linarith only [a9.2, a8.2, a7.2, a6.2, a5.2, a4.2, a3.2, a2.2, a1.2, a1.1]

theorem boundary {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) :
    0 < (-1 : ℝ)^n * (W n).eval (-(bound n)) := by
  by_cases hn : n ≤ 5
  · interval_cases n <;>
      norm_num [bound, h.init0, h.init1, h.init2, h.init3, h.init4, h.init5,
        eval_add, eval_sub, eval_mul, eval_pow]
  · rw [show bound n = 140 by unfold bound; split_ifs <;> first | omega | rfl]
    cases n with
    | zero => omega
    | succ k => exact (signedEval_pos h k).1

end Ladder
