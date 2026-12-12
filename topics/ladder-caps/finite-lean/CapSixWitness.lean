import SixCalcRows
import SixTransfer
import LaguerreCriterion

namespace Six

open Polynomial

theorem cap_six_graph_witness : ¬ (poly 6 89).Splits := by
  intro hs
  exact not_lt_of_ge (LadderMark.real_split_laguerre _ (poly_output 6 89 ▸ hs) (-33/5)) negative

#print axioms cap_six_graph_witness

end Six
