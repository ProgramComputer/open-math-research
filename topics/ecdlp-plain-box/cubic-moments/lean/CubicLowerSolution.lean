import CubicSolution
import ConstantReference
import CubicConstant

namespace CubicLowerSolution

private theorem count_eq_points {p X : ℕ} [Fact p.Prime] (b : ZMod p) :
    BlindInterval.count p X b = (CubicMoment.points p X b : ℤ) := by
  unfold BlindInterval.count CubicMoment.points VerticalMoment.pointCount BlindInterval.abscissae
  simp only [BlindInterval.ordinates, Finset.card_filter, Finset.sum_product]
  push_cast
  rfl

theorem checkedLower : BlindInterval.LowerTail := by
  intro p X _ hp h₁₀ hX b hb
  have hcoeff : BlindInterval.coefficients p = (Finset.univ.erase 0 : Finset (ZMod p)) := by
    ext u
    simp [BlindInterval.coefficients]
  have h := CubicConstant.half_count h₁₀ hX hb
  simp only [BlindInterval.lowerTailScalars, hcoeff, count_eq_points]
  have hn : (1 : ℕ) ≤ p := by omega
  apply Int.ofNat_le.mp
  push_cast [Nat.cast_sub hn]
  exact h

end CubicLowerSolution

#print axioms CubicLowerSolution.checkedLower
