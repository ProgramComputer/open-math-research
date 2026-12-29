import EctModel

/-! The proposed large-processor ratio, Dutton and Mao, PDCS 2007, abstract.
The gap is uniform even allowing an arbitrary additive constant at each
processor count. The exact time formulas give the stronger lower bound. -/
namespace ECT

def Claim : Prop :=
  (30 / 13 : ℝ) < 58 / 25 ∧
  ∀ n : ℕ, 0 < n →
    (∀ q : ℕ, 0 < q →
      let l := q * (25*n)
      (∃ s, Feasible n l s ∧ Makespan n l s (1355*n^2*q : ℝ)) ∧
      (∃ s, Greedy n l s) ∧
      ∀ s, Greedy n l s → Makespan n l s ((l:ℝ) * (126*n-3))) ∧
    (12 ≤ n → ∀ b : ℝ, ∃ q : ℕ, 0 < q ∧
      let l := q * (25*n)
      ∃ s d, Feasible n l s ∧ Makespan n l s d ∧
        ∀ g, Greedy n l g → ¬ By n l g (58/25 * d + b))

end ECT
