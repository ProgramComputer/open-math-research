import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt

/- An independent check of the distance version of (26). The source's
   minimum is attained, but the argument only needs the infimum. -/
namespace Growth
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def distStar (f : E → ℝ) (x : E) : ℝ :=
  sInf {r | ∃ p : E, (∀ y, f p ≤ f y) ∧ r = ‖x - p‖}

def DistanceClaim : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (L : ℝ) (n : ℕ) (x g : ℕ → E) (u : ℕ → ℝ)
    (z : E) (_hz : ∀ y, f z ≤ f y) (_hL : 0 < L)
    (_hcv : ∀ (v w : E) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
       f (a • v + b • w) ≤ a * f v + b * f w)
    (_hqg : ∀ y, f y - f z ≤ L / 2 * (distStar f y) ^ 2)
    (_h0 : u 0 = 1)
    (_hs : ∀ i < n, u (i+1) = u i / 2 + Real.sqrt ((u i / 2)^2 + 2))
    (_hg : ∀ i < n, ∀ y, f y ≥ f (x i) + ⟪g i, y - x i⟫)
    (_hx : ∀ i < n, x (i+1) = x i - (1 / (L * u (i+1))) • g i),
    f (x n) - f z ≤ L / (2 * u n) * (distStar f (x 0)) ^ 2

end Growth
