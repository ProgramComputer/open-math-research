import SidesTest

noncomputable section
namespace CellAverage
open Finset

/-- Both parity estimates concern precisely the indices 1,...,m-1.
The odd estimate includes the last index in the formula for the side. -/
def VSumTest : Prop :=
  ∀ n : ℕ, ∀ c d : ℝ, 0 < c → 0 < d → c*capacity n < 1 → d*capacity n < 1 →
    ∀ m : ℕ, 0 < m →
    (n = 2*m → (∑ t ∈ range (m-1), sideWeight n c d (t+1)) <
      (20*(m:ℝ)-11)/(28*(m:ℝ))) ∧
    (n = 2*m-1 → (∑ t ∈ range (m-1), sideWeight n c d (t+1)) < 3/4)

end CellAverage
