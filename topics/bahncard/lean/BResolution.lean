import BAdmissible
import BGrid
import BQuantile

namespace Card

/-- Exact bisection is optimal. At zero risk aversion, the two
forward-Euler switch conventions give strict bounds in opposite directions. -/
theorem resolution : Result := ⟨exact_search, grid_search⟩

#print axioms resolution
#print axioms grid_search

/-- The joint conclusion in the paper's quantile convention. -/
theorem paper_resolution : PaperClaim := ⟨resolution,quantile_eq⟩

#print axioms paper_resolution

/-- Every global CDF solution has the same parameter. Any continuous
extension following the equations beyond a rejection exhibits the
corresponding strict failure inside the extension interval. -/
theorem decision : DecisionClaim := by
  refine ⟨paper_resolution,?_⟩
  intro m
  obtain ⟨x,hx,best,⟨f,law,sys,_,_⟩,_,sign,_⟩ := paper_resolution.1.1 m
  refine ⟨x,hx,best,?_,?_⟩
  · intro l hl
    constructor
    · rintro ⟨g,hg,eq⟩
      obtain ⟨r,H,hit⟩ := valid_end hg eq hl
      exact (sign l hl g r H).2.2.mp hit
    · rintro rfl
      exact ⟨f,law,sys⟩
  intro l hl g r H w t ext
  obtain ⟨high,low,_⟩ := sign l hl g r H
  exact ⟨fun lt => ext.high hl.1 (high.mpr lt),fun lt => ext.low hl.1 H (low.mpr lt)⟩

#print axioms decision

end Card
