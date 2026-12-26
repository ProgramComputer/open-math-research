import QKernelTest

noncomputable section
namespace CellAverage

/-- The scalar equation characterizes the block rate on its positive
branch below the first pole. The second coefficient is smaller. -/
def QRateTest : Prop :=
  ∀ n : ℕ, 0 < n → ∀ u : ℝ, 0 < u → u < 1 → ∀ a : ℝ,
    let c := (1+u)*a
    let d := (1-u)*a
    a = blockRate n u ↔ 0 < a ∧ c*capacity n < 1 ∧ c*d*qSecular n c d = 1

end CellAverage
