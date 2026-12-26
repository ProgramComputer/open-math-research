import ObstructionTest
import Interior
import SmallRules

noncomputable section
namespace CellAverage

theorem via_obstruction : ObstructionTest := by
  intro h k _
  by_cases hn : 2 ≤ k/2
  · apply via_interior k hn
    intro u lo hi q b unit s r sx ry qs bs hz
    exact h ⟨k/2,u,q,s,r,hn,lo,hi,b,unit,sx,ry,qs,bs,hz⟩
  apply reduction k
  intro u lo _
  rcases (show k/2 = 0 ∨ k/2 = 1 by omega) with e | e
  · rw [e]
    exact rule_zero u
  · rw [e]
    exact rule_one u lo

#print axioms via_obstruction
end CellAverage
