import PowerConverse
import PowerShort
import PowerMixture
import PowerPrefix

namespace PowerOrder

theorem sufficient {p : ℝ} (hp : 0 < p) (i j : Job) (hl : Local p i j) : Global p i j := by
  apply lift_blocks
  intro t ht B
  rcases le_or_gt i.time j.time with h | h
  · exact short_first hp i j hl h t ht B
  rcases lt_or_ge p 1 with hc | hc
  · exact concave_step hp hc i j h t ht B (hl t ht)
  · exact convex_long hc i j hl h t ht B

/-- Bansal, Dürr, Thang and Vásquez, Conjecture 1. -/
theorem resolution : Claim :=
  fun _ hp i j => ⟨sufficient hp i j, necessary hp i j⟩

#print axioms concave_step
#print axioms resolution

end PowerOrder
