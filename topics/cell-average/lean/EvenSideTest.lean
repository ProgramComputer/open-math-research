import SpatialTest

noncomputable section
namespace CellAverage

def EvenSideTest : Prop :=
  ∀ n : ℕ, 2 ≤ n → n%2 = 0 → ∀ c d : ℝ, 0 < d → d < c → c*capacity n < 1 →
    0 ≤ bend n c d ∧ bend n c d < 1 ∧
    ∀ x y, |x| < 1 → |y| = 1 → val (evenAux n c d (bend n c d)) x y ≠ 0

end CellAverage
