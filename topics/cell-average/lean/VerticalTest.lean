import WaveBound
import BlockTest

noncomputable section
namespace CellAverage

/-- The optimizer cannot vanish on either vertical side. In odd
degree its value on the right side also has a uniform lower bound. -/
def VerticalTest : Prop :=
  ∀ n : ℕ, 0 < n → ∀ u : ℝ, 0 < u → u < 1 →
    ∀ q, BlockRoot n u q → val q 1 1 = 1 → ∀ y, |y| ≤ 1 →
      0 < val q 1 y ∧ (n%2 = 1 → 1/16 < val q 1 y) ∧
      ∀ x, |x| ≤ 1 → val q x y = 0 → |x| < 1

end CellAverage
