import FacilityUpper
import Lower

namespace TwoFacility

theorem resolution : Claim := by
  intro n hn
  refine ⟨?_,Lower.lower n hn⟩
  intro I C X di fc G hpop _
  rw [← hpop]
  exact G.upper (hpop.symm ▸ hn)

end TwoFacility

#print axioms TwoFacility.resolution
