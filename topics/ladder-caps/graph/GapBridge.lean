import GapArithmetic
import MarkedCompression

namespace LadderMark

open Polynomial

/-- A cap that permits at most one oversized component is evaluated by
the compressed marked transfer on the original ladder graph. -/
theorem cappedTransfer_eq_original (s n : ℕ) (h : 3*n + 1 < 2*(s+1)) :
    cappedTransfer s n = Six.poly s (n+1) := by
  apply cappedTransfer_eq_poly s n h
  intro k hk
  exact coeff_markedU_eq_markedAtSizeValue (X : ℝ[X]) n k
    (Nat.zero_le s |>.trans_lt (Finset.mem_Ioc.mp hk).1)

#print axioms cappedTransfer_eq_original

end LadderMark
