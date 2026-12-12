import CapActualWindow
import CapClassification
import CapClassificationCompare

namespace FiniteLadderCap

theorem original : Claim :=
  classification_of_tail_lower (fun s hs => CapSum.row_tail_lower s (by omega))

theorem intended : Intended.statement := intended_iff_claim.mpr original

#print axioms original
#print axioms intended

end FiniteLadderCap
