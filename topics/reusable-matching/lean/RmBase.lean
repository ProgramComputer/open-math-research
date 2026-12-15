import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Reuse
structure RankKit (R : Type) [Fintype R] where
  p : R → ℝ
  g : R → ℝ
  K : ℝ
  pnonneg : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1
  big : 100 ≤ K
  atoms : ∀ i, g i = 0 ∨ 1 ≤ g i
  upper : ∀ i, g i ≤ K
  low : ∑ i, (if g i = 0 then p i else 0) = 1/20
  mean : 10000 ≤ ∑ i, p i * g i
  tail : ∀ x : ℝ, 0 ≤ x → x * (∑ i, if x ≤ g i then p i else 0) ≤ 1
  rare : ∀ x : ℝ, 2 < x → x * (∑ i, if x ≤ g i then p i else 0) ≤ 1/100
end Reuse
