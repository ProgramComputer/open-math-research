import Routes
import Lower

namespace Yard
theorem resolution : Claim := by
  refine ⟨left,right,serve,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  intro T C D ok
  exact prefix_cost ok

#print axioms resolution
end Yard
