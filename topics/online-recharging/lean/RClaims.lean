import RRandom
import RRational

/-! Joint specification. This module and its project imports contain
no proof of any of the asserted properties. -/
namespace Recharge

def PositiveBenchmarks : Prop :=
  ∀ n : ℕ, 0 < n → ∀ c : ℝ, c < n →
    ∃ p : Box, p.n = n ∧
      (∀ i, p.r i = 1 ∧ p.charge i = p.B ∧ p.release i = p.B) ∧
      (∀ d, Allowed p d → 0 < optimum p d) ∧ ¬ Possible p .cost c

def Guarantees : Prop :=
  OnlineOptimum ∧ Sharp ∧ PositiveBenchmarks ∧ RationalOptimum ∧ RandomComparison

end Recharge
