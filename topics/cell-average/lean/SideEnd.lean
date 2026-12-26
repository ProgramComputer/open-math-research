import SideEndTest
import SideFirst
import SideLast

namespace CellAverage

theorem via_side_end : SideEndTest := by
  intro m hm c d hd dc pc
  exact ⟨sideWeight_last hm hd dc pc,fun h => sideWeight_first h hd dc pc⟩

#print axioms via_side_end
end CellAverage
