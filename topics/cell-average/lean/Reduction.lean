import OpenTest
import CompareOCAD
import ClosedRule
import SwapRule

namespace CellAverage

theorem reduction : OpenReduction := by
  intro k cert θ lo hi
  apply (OriginalOCAD.claim_iff k lo hi).mp
  apply closed_rule lo hi
  apply approximate_open (k:=k) lo hi
  intro u a b ne
  rcases ne.lt_or_gt with v | v
  · have q := swap_rule (cert (-u) (neg_pos.mpr v) (by linarith))
    simpa only [neg_neg] using q
  exact cert u v b

#print axioms reduction
end CellAverage
