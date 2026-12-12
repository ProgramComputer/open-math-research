import LadderMarkTransfer
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace CapMarkedGrowth

open LadderMark Polynomial

def total {α R : Type*} [AddMonoid R] (xs : List α) (f : α → R) : R :=
  (xs.map f).sum

private theorem total_add {α : Type*} (xs : List α) (f g : α → ℝ) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change f x+g x+total xs (fun a => f a+g a) = (f x+total xs f)+(g x+total xs g)
    rw [ih]
    ring

theorem total_mul_left {α : Type*} (xs : List α) (c : ℝ) (f : α → ℝ) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change c*f x + total xs (fun y => c*f y) = c*(f x + total xs f)
    rw [ih, mul_add]

private theorem total_mul_right {α : Type*} (xs : List α) (c : ℝ) (f : α → ℝ) :
    total xs (fun x => f x * c) = total xs f * c := by
  simp only [mul_comm _ c, total_mul_left]

private theorem total_swap {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℝ) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => induction ys <;> simp_all [total]
  | cons x xs ih =>
    change total ys (f x) + total xs (fun a => total ys (f a)) =
      total ys (fun b => f x b + total xs (fun a => f a b))
    rw [ih, total_add]

private theorem total_mono {α : Type*} (xs : List α) (f g : α → ℝ)
    (h : ∀ x, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => exact add_le_add (h x) ih

private theorem total_nonneg {α : Type*} (xs : List α) (f : α → ℝ)
    (h : ∀ x, 0 ≤ f x) : 0 ≤ total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => exact add_nonneg (h x) ih

private theorem eval_total {α : Type*} (xs : List α) (u : ℝ) (f : α → ℝ[X]) :
    (total xs f).eval u = total xs (fun x => (f x).eval u) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change (f x+total xs f).eval u = (f x).eval u + total xs (fun y => (f y).eval u)
    rw [eval_add, ih]

def edge (t u : ℝ) (weights : List Weight) : ℝ :=
  total weights (fun w => t^w.2*u^w.1)

def V (t u : ℝ) (n : ℕ) (x : Stage) : ℝ :=
  (rowU t n x).eval u

theorem initial (t u : ℝ) (x : Stage) : V t u 0 x = edge t u (startWeights x) := by
  unfold V rowU edge
  change Polynomial.eval u (total _ _) = _
  simp only [eval_total, eval_mul, eval_C, eval_pow, eval_X]

theorem advance (t u : ℝ) (n : ℕ) (x : Stage) :
    V t u (n+1) x = total stages (fun y => V t u n y * edge t u (stepWeights y x)) := by
  unfold V
  rw [rowU]
  change Polynomial.eval u (total stages (fun y => total (stepWeights y x) _)) = _
  simp only [eval_total, eval_mul, eval_C, eval_pow, eval_X, edge, total_mul_right, mul_comm]

theorem output (t u : ℝ) (n : ℕ) :
    (markedU t n).eval u = total stages (fun x => V t u n x * edge t u (finishWeights x)) := by
  unfold markedU
  change Polynomial.eval u (total stages (fun x => total (finishWeights x) _)) = _
  simp only [eval_total, eval_mul, eval_C, eval_pow, eval_X, edge, V, total_mul_right, mul_comm]

private theorem edge_nonneg {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (weights : List Weight) :
    0 ≤ edge t u weights :=
  total_nonneg weights _ (fun _ => mul_nonneg (pow_nonneg ht _) (pow_nonneg hu _))

private theorem V_nonneg {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (n : ℕ) (x : Stage) :
    0 ≤ V t u n x := by
  induction n generalizing x with
  | zero => rw [initial]; exact edge_nonneg ht hu _
  | succ n ih =>
    rw [advance]
    exact total_nonneg stages _ (fun s => mul_nonneg (ih s) (edge_nonneg ht hu _))

def score (t u : ℝ) (n : ℕ) (q : Stage → ℝ) : ℝ :=
  total stages (fun x => V t u n x * q x)

private theorem score_step {t u L : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (q : Stage → ℝ)
    (hq : ∀ x, total stages (fun y => edge t u (stepWeights x y) * q y) ≤ L*q x) (n : ℕ) :
    score t u (n+1) q ≤ L * score t u n q := by
  unfold score
  calc
    _ = total stages (fun y =>
          total stages (fun x => V t u n x * (edge t u (stepWeights x y) * q y))) := by
      apply congrArg (total stages)
      funext y
      rw [advance, ← total_mul_right]
      simp only [mul_assoc]
    _ = total stages (fun x =>
          V t u n x * total stages (fun y => edge t u (stepWeights x y) * q y)) := by
      rw [total_swap]
      simp only [total_mul_left]
    _ ≤ total stages (fun x => V t u n x * (L*q x)) :=
      total_mono _ _ _ (fun x => mul_le_mul_of_nonneg_left (hq x) (V_nonneg ht hu n x))
    _ = _ := by
      simp only [mul_left_comm (V t u n _), total_mul_left]

private theorem score_bound {t u L C : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hL : 0 ≤ L)
    (q : Stage → ℝ) (hq : ∀ x, total stages (fun y => edge t u (stepWeights x y) * q y) ≤ L*q x)
    (hC : score t u 0 q ≤ C) (n : ℕ) : score t u n q ≤ C*L^n := by
  induction n with
  | zero => simpa using hC
  | succ n ih =>
    apply (score_step ht hu q hq n).trans
    rw [pow_succ, ← mul_assoc, mul_comm _ L]
    exact mul_le_mul_of_nonneg_left ih hL

/-- A coordinatewise certificate for the actual marked transfer yields a
geometric upper bound for its positive evaluations. -/
theorem marked_bound {t u L C : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hL : 0 ≤ L)
    (q : Stage → ℝ) (hq : ∀ x, total stages (fun y => edge t u (stepWeights x y) * q y) ≤ L*q x)
    (hC : total stages (fun x => edge t u (startWeights x) * q x) ≤ C*L)
    (hF : ∀ x, edge t u (finishWeights x) ≤ q x)
    (n : ℕ) : (markedU t n).eval u ≤ C*L^(n+1) := by
  rw [output]
  calc
    _ ≤ score t u n q := total_mono _ _ _ fun x =>
      mul_le_mul_of_nonneg_left (hF x) (V_nonneg ht hu n x)
    _ ≤ (C*L)*L^n := score_bound ht hu hL q hq (by simpa only [score, initial] using hC) n
    _ = _ := by rw [pow_succ]; ring

end CapMarkedGrowth
