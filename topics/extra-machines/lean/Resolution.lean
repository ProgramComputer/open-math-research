import Integral
import Forced

noncomputable section
namespace Extra

theorem resolution : Claim := by
  intro m _ n Ω _ μ _ A measurable
  exact uniformGap (threshold_integral μ A measurable) rfl

end Extra
end

#print axioms Extra.resolution
