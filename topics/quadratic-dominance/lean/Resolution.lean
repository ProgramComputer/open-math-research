import Dominance
import Patterns
import Upper

noncomputable section
namespace Congestion

namespace Example
theorem attained : Attained G := by
  have dom : Dominant G D := dominant_of_balance a b W hw balance
  have eq : 6233467 * total G D = 13972870 * total G O := by
    rw [costs.1,costs.2]
    ring
  refine ⟨D,O,dom,legal_right a b W hw,?_,?_,eq⟩
  · have h : (0 : ℝ) < size := by
      unfold size
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm P))
    rw [costs.2]
    exact mul_pos h (by norm_num)
  · intro s hs
    linarith only [eq,upper G D s dom hs]
end Example

theorem resolution : Claim :=
  ⟨fun _ _ _ _ _ g D O => upper g D O, Resource Example.P Example.T, inferInstance,
    Example.G, Example.attained⟩

#print axioms Congestion.resolution

end Congestion
