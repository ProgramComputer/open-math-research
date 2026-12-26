import QKernelTest

noncomputable section
namespace CellAverage
open Finset

/-- Normalized derivative of the degree j+1 Legendre polynomial. -/
def sideWave (j : ℕ) (y : ℝ) := rowVal (legD j) y / capacity j

/-- The final term has no lower x kernel. For odd n its x index
is one, and for even n its x index is zero. -/
def sideWeight (n : ℕ) (c d : ℝ) (j : ℕ) :=
  c*d*kernelValue (2*j) d *
    (kernelValue (n-2*j) c - if j = n/2 then 0 else kernelValue (n-2*j-2) c)

/-- The normalized optimizer on x = 1 is a convex combination of
even normalized derivatives. Its weights depend only on n and u. -/
def SidesTest : Prop :=
  ∀ n : ℕ, 0 < n → ∀ u : ℝ, 0 < u → u < 1 →
    let c := (1+u)*blockRate n u
    let d := (1-u)*blockRate n u
    (∀ j ≤ n/2, 0 < sideWeight n c d j) ∧
    (∑ j ∈ range (n/2+1), sideWeight n c d j) = 1 ∧
    ∀ q, BlockRoot n u q → val q 1 1 = 1 → ∀ y,
      val q 1 y = ∑ j ∈ range (n/2+1), sideWeight n c d j * sideWave (2*j) y

end CellAverage
