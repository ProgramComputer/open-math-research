import SidesTest

noncomputable section
namespace CellAverage

/-- Here m is the ceiling of n/2. Thus the odd estimate also includes
the last summand of the side formula, at j = m-1. -/
def SidesBoundTest : Prop :=
  ∀ (n : ℕ) (c d : ℝ), 0 < c → 0 < d → c*capacity n < 1 → d*capacity n < 1 →
    ∀ m j : ℕ, 0 < j → j < m →
      let i := m-j
      (n = 2*m → sideWeight n c d j ≤
        capacity n * (4*(i:ℝ)+1) * (2*(j:ℝ)+1) /
          ((i:ℝ)*(j:ℝ)*(4*((m:ℝ)+i+1)^2-1)*(2*((m:ℝ)+j)+3))) ∧
      (n = 2*m-1 → sideWeight n c d j ≤
        capacity n * (4*(i:ℝ)-1) * (2*(j:ℝ)+1) /
          ((2*(i:ℝ)-1)*(j:ℝ)*(4*((m:ℝ)+i)^2-1)*((m:ℝ)+j+1)))

end CellAverage
