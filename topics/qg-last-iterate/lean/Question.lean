import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Last-iterate bound for the decreasing subgradient method

B. Goujaud, A. Taylor and A. Dieuleveut, arXiv:2205.15033v1, Definition 1.1
(p. 2), subdifferential definition (p. 3), Algorithm 6 and Conjecture A.3
(p. 18). We follow the inequality sign in (26).
-/

namespace Growth

open scoped RealInnerProductSpace

/-- State the growth bound and the conclusion for every minimizer.
In the paper's Euclidean setting, the minimum of these squared distances
is attained at the nearest minimizer. Thus both bounds express exactly
the distance formulation. Only the first `n` subgradients are used. -/
def Claim : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (L : ℝ) (z : E) (n : ℕ) (u : ℕ → ℝ) (x g : ℕ → E),
    0 < L →
    (∀ (v w : E) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • v + b • w) ≤ a * f v + b * f w) →
    (∀ y, f z ≤ f y) →
    (∀ y w, (∀ v, f w ≤ f v) → f y - f w ≤ L / 2 * ‖y - w‖ ^ 2) →
    u 0 = 1 →
    (∀ k < n, u (k + 1) = u k / 2 + Real.sqrt ((u k / 2) ^ 2 + 2)) →
    (∀ k < n, ∀ y, f (x k) + ⟪g k, y - x k⟫ ≤ f y) →
    (∀ k < n, x (k + 1) = x k - (1 / (L * u (k + 1))) • g k) →
    f (x n) - f z ≤ L / (2 * u n) * ‖x 0 - z‖ ^ 2

end Growth
