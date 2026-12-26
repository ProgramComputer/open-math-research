import SpatialTest

noncomputable section
namespace CellAverage

/-- Only interior common zeros matter. The determinant here is the
divided-difference polynomial evaluated by the residual functional. -/
def InteriorNonvanishing (n : ℕ) : Prop :=
  ∀ u, 0 < u → u < 1 → ∀ q : Poly, BlockRoot n u q → val q 1 1 = 1 →
    ∀ s r, |s| < 1 → |r| < 1 → val q s r = 0 → val (second n u) s r = 0 →
      residual u (blockRate n u) (detPoly q (second n u) s r) ≠ 0

def InteriorTest : Prop :=
  ∀ k : ℕ, 2 ≤ k/2 → InteriorNonvanishing (k/2) →
    ∀ θ : ℝ, -1 ≤ θ → θ ≤ 1 → OriginalOCAD.AtDegree k θ

end CellAverage
