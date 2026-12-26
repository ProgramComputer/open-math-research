import PathTest

/-!
The parameter u in (0,1] is the original boundary anisotropy. The
coefficient a multiplying the boundary functional is the reciprocal
of the largest boundary-to-area quotient on squares.
-/
noncomputable section
namespace CellAverage

def squareRate (n : ℕ) (u : ℝ) := sInf (ratios u (squares (2*n)))

structure BestRoot (n : ℕ) (u : ℝ) (q : Poly) : Prop where
  degree : Degree n q
  nonzero : q ≠ 0
  areaPositive : 0 < area (square q)
  boundaryPositive : 0 < boundary u (square q)
  attained : area (square q) / boundary u (square q) = squareRate n u
  maximal : ∀ p, Degree n p → p ≠ 0 →
    boundary u (square p) / area (square p) ≤ boundary u (square q) / area (square q)
  psd : ∀ p, Degree n p → 0 ≤ residual u (squareRate n u) (square p)
  annQ : ∀ p, Degree n p → residual u (squareRate n u) (product q p) = 0

/-- Attainment, variation and continuity of the value need no
assumption on simplicity of the maximizing space. -/
def SquareMaxTest : Prop :=
  ∀ n : ℕ, Along (squareRate n) ∧ ∀ u, 0 < u → u ≤ 1 →
    0 < squareRate n u ∧ squareRate n u ≤ 1/2 ∧ ∃ q, BestRoot n u q

/-- No nonzero maximizing row has zero corner. This implies uniqueness
up to scale because all maximizing rows belong to the same kernel. -/
def CornerCondition (n : ℕ) : Prop :=
  ∀ u, 0 < u → u ≤ 1 → ∀ q, Degree n q → q ≠ 0 →
    residual u (squareRate n u) (square q) = 0 → val q 1 1 ≠ 0

/-- After normalization at (1,1) the maximizing polynomial depends
continuously on the parameter, on every coefficient test. -/
def SquareCornerTest : Prop :=
  ∀ n : ℕ, CornerCondition n → ∃ Q : ℝ → Poly,
    (∀ u, 0 < u → u ≤ 1 → BestRoot n u (Q u) ∧ val (Q u) 1 1 = 1 ∧
      ∀ p, Degree n p → residual u (squareRate n u) (square p) = 0 →
        ∀ w, p w = val p 1 1 * Q u w) ∧
    ∀ w, Along (fun u => Q u w)

end CellAverage
