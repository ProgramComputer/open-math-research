import LadderData
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

open Polynomial

namespace Ladder

def bound (n : ℕ) : ℝ :=
  if n ≤ 1 then 2 else if n ≤ 3 then 12 else if n ≤ 5 then 25 else 100

theorem bound_pos (n : ℕ) : 0 < bound n := by
  unfold bound
  split_ifs <;> norm_num

theorem bound_mono : Monotone bound := by
  intro m n hmn
  unfold bound
  split_ifs <;> first | omega | norm_num

private def signedEval (W : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  (-1 : ℝ)^n * (W n).eval (-100)

private theorem signedEval_rec {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) :
    signedEval W (n+6) = 199 * signedEval W (n+5) - 600 * signedEval W (n+4) -
      1069900 * signedEval W (n+3) - 990000 * signedEval W (n+2) -
      101000000 * signedEval W (n+1) - 100000000 * signedEval W n := by
  unfold signedEval
  rw [h.recur n]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, pow_add]
  norm_num
  ring

private def signedDifference (W : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  signedEval W (n+2) - 133 * signedEval W (n+1)

-- The coefficients come from successive division of the recurrence by the factor
-- corresponding to the difference U(n+1) - 133 U(n).
private theorem signedDifference_rec {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) :
    signedDifference W (n+6) =
      66 * signedDifference W (n+5) + 8178 * signedDifference W (n+4) +
      17774 * signedDifference W (n+3) + 1373942 * signedDifference W (n+2) +
      81734286 * signedDifference W (n+1) + 10770660038 * signedEval W (n+2) := by
  unfold signedDifference
  change signedEval W (n+2+6) - 133 * signedEval W (n+7) = _
  rw [signedEval_rec h (n+2)]
  ring

private theorem signedEval_pos {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) :
    0 < signedEval W (n+1) ∧ 0 < signedDifference W n := by
  have u0 : signedEval W 0 = 1 := by norm_num [signedEval, h.init0]
  have u1 : signedEval W 1 = 99 := by norm_num [signedEval, h.init1, eval_add]
  have u2 : signedEval W 2 = 19201 := by
    norm_num [signedEval, h.init2, eval_add, eval_mul, eval_pow]
  have u3 : signedEval W 3 = 2701699 := by
    norm_num [signedEval, h.init3, eval_add, eval_mul, eval_pow]
  have u4 : signedEval W 4 = 419207401 := by
    norm_num [signedEval, h.init4, eval_add, eval_mul, eval_pow]
  have u5 : signedEval W 5 = 61059093499 := by
    norm_num [signedEval, h.init5, eval_add, eval_mul, eval_pow]
  have u6 : signedEval W 6 = 8979579415601 := by
    have hr := signedEval_rec h 0
    norm_num [u0, u1, u2, u3, u4, u5] at hr
    exact hr
  have u7 : signedEval W 7 = 1297166966265299 := by
    have hr := signedEval_rec h 1
    norm_num [u1, u2, u3, u4, u5, u6] at hr
    exact hr
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 6
    · interval_cases n <;>
        simp only [signedDifference, Nat.reduceAdd, u1, u2, u3, u4, u5, u6, u7] <;>
        norm_num
    · let k := n - 6
      have hk' : n = k+6 := by
        dsimp [k]
        omega
      rw [hk']
      have a := ih (k+5) (by omega)
      have b := ih (k+4) (by omega)
      have c := ih (k+3) (by omega)
      have d := ih (k+2) (by omega)
      have e := ih (k+1) (by omega)
      refine ⟨?_, ?_⟩
      · have ha := a.1
        have hd := a.2
        change 0 < signedEval W (k+7) - 133 * signedEval W (k+6) at hd
        change 0 < signedEval W (k+7)
        linarith only [ha, hd]
      · rw [signedDifference_rec h]
        linarith only [a.2, b.2, c.2, d.2, e.2, e.1]

theorem boundary {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) :
    0 < (-1 : ℝ)^n * (W n).eval (-(bound n)) := by
  by_cases hn : n ≤ 5
  · interval_cases n <;>
      norm_num [bound, h.init0, h.init1, h.init2, h.init3, h.init4, h.init5,
        eval_add, eval_mul, eval_pow]
  · rw [show bound n = 100 by unfold bound; split_ifs <;> first | omega | rfl]
    cases n with
    | zero => omega
    | succ k => exact (signedEval_pos h k).1

end Ladder
