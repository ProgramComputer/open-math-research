import RowStartTest

noncomputable section
namespace CellAverage

/-- Only polynomial data at the start. No prescribed nodes, weights,
root counts, Jacobian conditions or leading matrix tests. -/
structure RowFamily (n : ℕ) where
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
  coefQ : ∀ w, Along (fun u => q u w)
  coefB : ∀ w, Along (fun u => b u w)
  rate : Along a
  initial : ∃ f g v : RowFn, q 1 = rowXPoly f ∧ b 1 = rowAux f g v ∧
    RowDegree n f ∧ f (entry n) ≠ 0 ∧
    RowDegree (n+1) g ∧ g ≠ 0 ∧ (∀ i < n+1, g (fun j => moment (j+i)) = 0) ∧ RowDegree 1 v
  exclude : ∀ u, 0 < u → u < 1 → ∀ s r, |s| ≤ 1 → |r| ≤ 1 →
    val (q u) s r = 0 → val (b u) s r = 0 →
    |s| < 1 ∧ |r| < 1 ∧ residual u (a u) (detPoly (q u) (b u) s r) ≠ 0

def FamilyTest : Prop :=
  ∀ k : ℕ, Nonempty (RowFamily (k/2)) →
  ∀ θ : ℝ, -1 ≤ θ → θ ≤ 1 → OriginalOCAD.AtDegree k θ

end CellAverage
