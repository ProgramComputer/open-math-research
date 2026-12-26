import MaxTest
import RowRootTest

noncomputable section
namespace CellAverage

/-- At the initial parameter every optimizer is independent of y.
The x row has exact degree n and its real roots are simple and
interior. Its corner value is nonzero without a uniqueness hypothesis. -/
def SquareEndTest : Prop :=
  ∀ n : ℕ, 0 < n → ∀ q, BestRoot n 1 q →
    val q 1 1 ≠ 0 ∧
    ∃ f, q = rowXPoly f ∧ RowDegree n f ∧ f (entry n) ≠ 0 ∧
      ∃ x, RowRoots n f x

end CellAverage
