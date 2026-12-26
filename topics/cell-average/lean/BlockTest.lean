import MaxTest
import LegendreData

noncomputable section
namespace CellAverage

def Block (n : ℕ) (p : Poly) : Prop :=
  ∀ i j, i%2 ≠ n%2 ∨ j%2 ≠ 0 → coeff p i j = 0

def blockSquares (n : ℕ) (p : Poly) : Prop := ∃ q, Degree n q ∧ Block n q ∧ p = square q
def blockRate (n : ℕ) (u : ℝ) := sInf (ratios u (blockSquares n))

structure BlockRoot (n : ℕ) (u : ℝ) (q : Poly) : Prop where
  degree : Degree n q
  block : Block n q
  nonzero : q ≠ 0
  attained : area (square q) / boundary u (square q) = blockRate n u
  psd : ∀ p, Degree n p → Block n p → 0 ≤ residual u (blockRate n u) (square p)
  annQ : ∀ p, Degree n p → residual u (blockRate n u) (product q p) = 0

def BlockMaxTest : Prop :=
  ∀ n : ℕ, Along (blockRate n) ∧ ∀ u, 0 < u → u ≤ 1 →
    0 < blockRate n u ∧ blockRate n u ≤ 1/2 ∧ ∃ q, BlockRoot n u q

def BlockCorner (n : ℕ) : Prop :=
  ∀ u, 0 < u → u ≤ 1 → ∀ q, BlockRoot n u q → val q 1 1 ≠ 0

def BlockCornerTest : Prop :=
  ∀ n : ℕ, BlockCorner n → ∃ Q : ℝ → Poly,
    (∀ u, 0 < u → u ≤ 1 → BlockRoot n u (Q u) ∧ val (Q u) 1 1 = 1 ∧
      ∀ p, Degree n p → Block n p → residual u (blockRate n u) (square p) = 0 →
        ∀ w, p w = val p 1 1 * Q u w) ∧
    ∀ w, Along (fun u => Q u w)

def ProductPosTest : Prop :=
  ∀ n : ℕ, ∀ μ β : ℕ → ℝ,
    (∀ f, RowDegree n f → f ≠ 0 → 0 < rowMul f f μ) →
    (∀ f, RowDegree n f → f ≠ 0 → 0 < rowMul f f β) →
    ∀ p, Degree n p → p ≠ 0 → 0 < square p (fun i j => μ i * β j)

def BlockEndTest : Prop :=
  ∀ n : ℕ, 0 < n → ∀ q, BlockRoot n 1 q →
    val q 1 1 ≠ 0 ∧ ∃ f, q = rowXPoly f ∧ RowDegree n f ∧ f (entry n) ≠ 0

end CellAverage
