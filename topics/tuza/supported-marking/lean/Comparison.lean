import Specification
import MarkingCover

namespace SupportedCover

theorem verified : Claim := fun G P => TuzaMarking.supported_cover G P

#print verified
#print axioms verified

end SupportedCover
