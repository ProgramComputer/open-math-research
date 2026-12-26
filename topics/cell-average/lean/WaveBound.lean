import RowTrace

noncomputable section
namespace CellAverage

def WaveBound : Prop :=
  ∀ l : ℕ, 0 < l → l%2 = 0 → ∀ y : ℝ, |y| ≤ 1 →
    (if l = 2 then (-1:ℝ)/4 else -1/6) ≤ rowVal (legD l) y / capacity l

end CellAverage
