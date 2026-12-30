import Dynamics

noncomputable section
namespace Mixing
open Finset

variable {a b A B l g H : ℝ}

lemma money_false (a b A B l p : ℝ) (n : ℕ) :
    money a b A B l p (fun _ => false) n = n*B := by
  induction n with
  | zero => simp [money]
  | succ n ih => rw [money, ih]; simp [fee, add_mul]

lemma money_true (a b A B l : ℝ) (n : ℕ) :
    money a b A B l 0 (fun _ => true) n = n*A := by
  have e (i : ℕ) : run a b 0 (fun _ => true) i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [run, ih]; simp [step]
  induction n with
  | zero => simp [money]
  | succ n ih => rw [money, ih, e]; simp [fee, add_mul]

lemma pure_max (hu : ∀ w n, money a b A B l 0 w n ≤ n*(max A B)+H) :
    Wins (money a b A B l 0) SimpleWord := by
  rcases le_total A B with h|h
  · refine wins_of_sandwich (simple_pure false) (B := 0) ?_ hu
    intro n
    simp [money_false, max_eq_right h]
  · refine wins_of_sandwich (simple_pure true) (B := 0) ?_ hu
    intro n
    simp [money_true, max_eq_left h]

/-- For a nonpositive coefficient of the state in the first reward,
charge a multiple of the change in squared distance from 1. -/
lemma nonpos_wins (ha : |a| < 1) (hb : |b| < 1) (hl : l ≤ 0) :
    Wins (money a b A B l 0) SimpleWord := by
  have hp : 0 < 2*(1-a) := by linarith [(abs_lt.mp ha).2]
  let c := -l/(2*(1-a))
  have hc : 0 ≤ c := div_nonneg (neg_nonneg.mpr hl) hp.le
  have eq : c*(2*(1-a)) = -l := div_mul_cancel₀ _ hp.ne'
  have sq {z : ℝ} (hz : |z| < 1) (t : ℝ) : 0 ≤ c*((1-z^2)*t^2) := by
    have h := abs_lt.mp hz
    have h' : 0 ≤ 1-z^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 1+z by linarith)]
    exact mul_nonneg hc (mul_nonneg h' (sq_nonneg _))
  have one (d : Bool) (x : ℝ) :
      fee A B l d x + c*((1-step a b d x)^2 - (1-x)^2) ≤ max A B := by
    cases d
    · simp only [fee, step, Bool.false_eq_true, ite_false]
      linarith [le_max_right A B, sq hb (1-x)]
    · simp only [fee, step, ite_true]
      linarith [le_max_left A B, sq ha x, congrArg (fun t => t*x) eq]
  apply pure_max (H := c)
  intro w n
  have h : money a b A B l 0 w n + c*(1-run a b 0 w n)^2 ≤ n*max A B+c := by
    induction n with
    | zero => simp [money, run]
    | succ n ih =>
      rw [money, run, Nat.cast_succ]
      linarith [one (w n) (run a b 0 w n)]
  exact (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _))).trans h

end Mixing
end
