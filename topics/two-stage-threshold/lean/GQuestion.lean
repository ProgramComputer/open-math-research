import KPolynomial

/-!
# Ketcheson's two-stage comparison

The explicit definition is the polynomial one used in the companion result
on odd orders. The implicit definition is the fixed-step formula in §5.3
of the same dissertation, with the current derivative kept separate.
<https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=77>
-/

noncomputable section
namespace Threshold
open Polynomial

/-- A $k$-step implicit formula of order at least $d$ with SSP coefficient
at least the positive number $r$. The entry $i$ is at lag $i+1$, $b$ is
the coefficient of the current derivative. In the backward coordinate
the derivative has a minus sign. Testing all polynomials of degree at most
$d$ is the order requirement (2.8) in that coordinate. -/
def Implicit (k d : ℕ) (r : ℝ) : Prop :=
  ∃ (α β : Fin k → ℝ) (b : ℝ), 0 ≤ b ∧
    (∀ i, 0 ≤ β i ∧ r * β i ≤ α i) ∧
    ∀ f : ℝ[X], f.natDegree ≤ d →
      ∑ i : Fin k, (α i * f.eval (↑(i.val + 1) : ℝ) -
        β i * (derivative f).eval (↑(i.val + 1) : ℝ)) =
      f.eval 0 + b * (derivative f).eval 0

/-- The optimal coefficient, with zero adjoined for empty positive ranges. -/
def implicitC (k d : ℕ) : ℝ :=
  sSup (insert 0 {r : ℝ | 0 < r ∧ Implicit k d r})

/-- The optimal explicit and implicit values coincide one order apart,
and each is realized at some finite history. At every odd order from
three on, the implicit coefficient of the preceding order is strictly
larger. Both assertions concern global optima over all finite histories. -/
def TwoStageComparison : Prop :=
  ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧
    (∀ k : ℕ, 1 ≤ k → polyR 2 k (2*n+1) ≤ r ∧ implicitC k (2*n+2) ≤ r) ∧
    (∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      PolyFeasible 2 k (2*n+1) r ∧ Implicit k (2*n+2) r ∧
      polyR 2 k (2*n+1) = r ∧ implicitC k (2*n+2) = r) ∧
    (1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ r < implicitC k (2*n))

end Threshold
