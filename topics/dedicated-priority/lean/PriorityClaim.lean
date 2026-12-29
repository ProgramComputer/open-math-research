import PriorityModel

/-! Strict failure of optimality in the unbounded, discounted two-tier model.
Every stationary rule serving A at the initial state loses to one fixed rule.
The loads use the dedicated rate for each class, in the order A, B, C. -/

namespace Dedicated

def Claim : Prop :=
  (3 * 10000 < 1 * 40000 ∧ 3 * 10000 < 1 * 60000) ∧
  ((1:ℝ) / 40000 < 1 ∧ (1:ℝ) / 60000 < 1 ∧ (1:ℝ) / 1000 < 1) ∧
  (∀ a : Action, rateA a + rateB a + rateC a + stay a + 3 = 101003) ∧
  (∀ π : Rule, feasible π → ∀ x, BddAbove (totals π x)) ∧
  ∃ w : Rule, feasible w ∧ ∀ π : Rule, feasible π → (π start).1 = 1 →
    value w start + 2433419/14000000 ≤ value π start

end Dedicated
