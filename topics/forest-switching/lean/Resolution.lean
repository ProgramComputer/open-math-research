import DelayProof
import Choices
import Discount

namespace Forest

theorem best : cost start winner = 83605/2048 := by
  rw [cost_formula winner_feasible,exact_ticks]
  norm_num

theorem worse (w : List Node) (h : feasible start w) (ne : w ≠ winner) :
    83606/2048 ≤ cost start w := by
  rw [cost_formula h]
  exact div_le_div_of_nonneg_right (by exact_mod_cast separation h ne) (by norm_num)

theorem fee_result : FeeClaim := by
  refine ⟨positive,winner_feasible,best,worse,?_⟩
  rintro ⟨π,w,up,h,f,opt⟩
  by_cases eq : w = winner
  · subst w
    exact opposite π f up
  · have g := (worse w h eq).trans (opt winner winner_feasible)
    rw [best] at g
    norm_num at g

theorem resolution : Claim := ⟨fee_result,Delay.result⟩

#print axioms resolution
end Forest
