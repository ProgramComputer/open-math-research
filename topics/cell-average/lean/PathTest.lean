import NodeTest
import TableCompact

/-! Hypotheses for continuity from the one-sided rule. The parameter is
the original nonnegative directional weight u, so the path starts at 1.
The endpoint 0 need not have the same root multiplicities. -/
noncomputable section
namespace CellAverage

def Along (t : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ v : ℕ → ℝ, (∀ i, 0 < v i ∧ v i ≤ 1) →
    Near v u → Near (fun i => t (v i)) (t u)

def signedJac (u a : ℝ) (q b : Poly) (s r : ℝ) :=
  jac q b s r * residual u a (detPoly q b s r)

structure GoodNodes (n : ℕ) (u a : ℝ) (q b : Poly) (x y : ℕ → ℝ) : Prop where
  distinct : ∀ i < n*(n+1), ∀ j < n*(n+1), i ≠ j → x j ≠ x i ∨ y j ≠ y i
  xCell : ∀ i < n*(n+1), |x i| < 1
  yCell : ∀ i < n*(n+1), |y i| < 1
  zerosQ : ∀ i < n*(n+1), val q (x i) (y i) = 0
  zerosB : ∀ i < n*(n+1), val b (x i) (y i) = 0
  signs : ∀ i < n*(n+1), 0 < signedJac u a q b (x i) (y i)

structure NodePath (n : ℕ) where
  q : ℝ → Poly
  b : ℝ → Poly
  a : ℝ → ℝ
  positive : 0 < n
  nonnegative : ∀ u, 0 < u → u ≤ 1 → 0 ≤ a u
  degreeQ : ∀ u, 0 < u → u ≤ 1 → Degree n (q u)
  degreeB : ∀ u, 0 < u → u ≤ 1 → Degree (n+1) (b u)
  corner : ∀ u, 0 < u → u ≤ 1 → val (q u) 1 1 = 1
  annQ : ∀ u, 0 < u → u ≤ 1 → ∀ p, Degree n p → residual u (a u) (product (q u) p) = 0
  annB : ∀ u, 0 < u → u ≤ 1 → ∀ p, Degree (n-1) p → residual u (a u) (product (b u) p) = 0
  regular : ∀ u, 0 < u → u ≤ 1 → RegularTop n (q u) (b u)
  coefQ : ∀ w, Along (fun u => q u w)
  coefB : ∀ w, Along (fun u => b u w)
  rate : Along a
  start : ∃ x y, GoodNodes n 1 (a 1) (q 1) (b 1) x y
  exclude : ∀ u, 0 < u → u < 1 → ∀ s r, |s| ≤ 1 → |r| ≤ 1 →
    val (q u) s r = 0 → val (b u) s r = 0 →
    |s| < 1 ∧ |r| < 1 ∧ residual u (a u) (detPoly (q u) (b u) s r) ≠ 0

def PathTest : Prop :=
  ∀ k : ℕ, Nonempty (NodePath (k/2)) →
  ∀ θ : ℝ, -1 ≤ θ → θ ≤ 1 → OriginalOCAD.AtDegree k θ

end CellAverage
