import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

namespace Six

open Polynomial

/-- A real polynomial that splits over the reals satisfies Laguerre's inequality
at every real point, including at roots of any multiplicity. -/
theorem laguerre (p : ℝ[X]) (h : p.Splits) (x : ℝ) :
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

/-- A real polynomial that does not split over the reals has a root with
nonzero imaginary part when viewed as a polynomial over the complex numbers. -/
theorem exists_nonreal_root (p : ℝ[X]) (hp : ¬ p.Splits) :
    ∃ z : ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by
  by_contra h
  apply hp
  refine Splits.of_splits_map_of_injective Complex.ofReal_injective
    (IsAlgClosed.splits (p.map Complex.ofRealHom)) ?_
  intro z hz
  have him : z.im = 0 := by
    by_contra hne
    exact h ⟨z, (mem_roots'.mp hz).2, hne⟩
  refine ⟨z.re, ?_⟩
  apply Complex.ext
  · exact Complex.ofReal_re z.re
  · exact (Complex.ofReal_im z.re).trans him.symm

end Six
