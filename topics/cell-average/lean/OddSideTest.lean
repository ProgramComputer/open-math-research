import AuxTest

noncomputable section
namespace CellAverage

/-- Uniform separation of the odd auxiliary polynomial from zero on
the two horizontal sides. No stationarity equation is assumed. -/
def OddSideTest : Prop :=
  ∀ n : ℕ, n%2 = 1 → ∀ c d : ℝ, 0 < d → d < c → c * capacity n < 1 →
    ∀ x y : ℝ, |x| ≤ 1 → |y| = 1 → 1/16 < val (oddAux n c d) x y

end CellAverage
