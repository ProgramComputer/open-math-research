import SidesTest

noncomputable section
namespace CellAverage

/-- In even degree the last index uses the full y kernel. Compare
its weight to the first instead of evaluating it at the pole. -/
def SideEndTest : Prop :=
  ∀ m : ℕ, 0 < m → ∀ c d : ℝ, 0 < d → d ≤ c → c*capacity (2*m) < 1 →
    sideWeight (2*m) c d m < sideWeight (2*m) c d 0 + 1/(4*(m:ℝ)) ∧
    (2 ≤ m → sideWeight (2*m) c d 1 < 1/(m:ℝ))

end CellAverage
