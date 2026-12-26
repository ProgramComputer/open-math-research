import FamilyTest
import RowBridge
import ContinueRule

noncomputable section
namespace CellAverage

def RowFamily.toPath {n : ℕ} (h : RowFamily n) : NodePath n where
  q := h.q
  b := h.b
  a := h.a
  positive := h.positive
  nonnegative := h.nonnegative
  degreeQ := h.degreeQ
  degreeB := h.degreeB
  corner := h.corner
  annQ := h.annQ
  annB := h.annB
  coefQ := h.coefQ
  coefB := h.coefB
  rate := h.rate
  start := by
    obtain ⟨f,g,v,eq,eb,df,cf,dg,ng,og,dv⟩ := h.initial
    have aq := h.annQ 1 zero_lt_one le_rfl
    rw [eq] at aq
    rw [eq,eb]
    exact via_row_bridge n (h.a 1) f g v h.positive df cf aq dg ng og dv
  exclude := h.exclude

theorem via_family : FamilyTest := by
  rintro k ⟨h⟩
  exact via_path k ⟨h.toPath⟩

#print axioms via_family

end CellAverage
