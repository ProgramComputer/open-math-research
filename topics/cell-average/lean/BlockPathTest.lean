import BlockTest

noncomputable section
namespace CellAverage

/-- A continuous normalized choice of a stationary polynomial in the
prescribed parity. No statement of global optimality across the other
parities is assumed. -/
def BlockPathTest : Prop :=
  ∀ n : ℕ, 0 < n →
    blockRate n 1 * 2 * capacity n = 1 ∧ Along (blockRate n) ∧
    ∃ Q : ℝ → Poly,
      Q 1 = rowXPoly (fun w => (1/capacity n)*legD n w) ∧
      (∀ u, 0 < u → u ≤ 1 → 0 < blockRate n u ∧ BlockRoot n u (Q u) ∧
        val (Q u) 1 1 = 1 ∧ ∀ p, BlockRoot n u p → val p 1 1 = 1 → p = Q u) ∧
      ∀ w, Along (fun u => Q u w)

end CellAverage
