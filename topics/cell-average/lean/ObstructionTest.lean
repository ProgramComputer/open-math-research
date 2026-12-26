import InteriorTest

noncomputable section
namespace CellAverage

/-- A necessary interior obstruction to failure in any total degree.
Its parameters need not coincide with those of a counterexample. -/
def SingularValue : Prop :=
  ∃ (n : ℕ) (u : ℝ) (q : Poly) (s r : ℝ), 2 ≤ n ∧ 0 < u ∧ u < 1 ∧
    BlockRoot n u q ∧ val q 1 1 = 1 ∧ |s| < 1 ∧ |r| < 1 ∧
    val q s r = 0 ∧ val (second n u) s r = 0 ∧
    residual u (blockRate n u) (detPoly q (second n u) s r) = 0

def ObstructionTest : Prop := ¬ SingularValue → OriginalOCAD.Conjecture32P

end CellAverage
