import GapArithmetic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Ring

namespace LadderMark

open Polynomial

/-- The same product-rule certificate as `Six.laguerre`, isolated here from
the complex-root imports that are unnecessary for a nonsplitting result. -/
theorem real_split_laguerre (p : ℝ[X]) (h : p.Splits) (x : ℝ) :
    0 ≤ (p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x := by
  induction h using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp
  | one => simp
  | mul f g _ _ hf hg =>
    have hprod :=
      add_nonneg (mul_nonneg (sq_nonneg (g.eval x)) hf)
        (mul_nonneg (sq_nonneg (f.eval x)) hg)
    convert hprod using 1 <;> try rfl
    simp only [derivative_mul, derivative_add, eval_add, eval_mul]
    ring

theorem cappedTransfer_nonsplit_of_check (a b : ℤ) (hb : b ≠ 0) (s n : ℕ)
    (h : jlaguerre (cappedJ a b s n) < 0) : ¬ (cappedTransfer s n).Splits := by
  intro hs
  exact not_lt_of_ge (real_split_laguerre _ hs (point a b))
    (cappedTransfer_laguerre_of_check a b hb s n h)

end LadderMark
