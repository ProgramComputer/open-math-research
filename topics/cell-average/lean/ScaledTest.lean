import LegendreData

noncomputable section
namespace CellAverage

def ScaledTest : Prop :=
  ∀ n : ℕ, 0 < n →
    edgeX (square (rowXPoly (legD n))) = capacity n ^ 2 ∧
    edgeY (square (rowXPoly (legD n))) = capacity n ∧
    area (square (rowXPoly (legD n))) = capacity n ∧
    (∀ i j, i%2 ≠ n%2 ∨ j%2 ≠ 0 → coeff (rowXPoly (legD n)) i j = 0) ∧
    ∀ h : ℝ, h * capacity n < 1 → ∀ f, RowDegree n f → f ≠ 0 →
      0 < rowMul f f (scaledMoment h)

end CellAverage
