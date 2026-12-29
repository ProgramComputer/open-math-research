import Average
import ReturnTime
import Interpolation
import SwapGain

noncomputable section
namespace Channels

theorem resolution : Claim := by
  have hc : (0 : ℝ) < scale := Nat.cast_pos.mpr scale_pos
  refine improve (fun x => val price x / scale) ((gain : ℝ) / scale) 40
    ?_ ?_ (div_lt_div_of_pos_right advantage hc) waiting
  · intro x hx
    obtain ⟨hl, hu⟩ := bounded_val price scale bounded_price x hx
    exact ⟨(by norm_num : (-40 : ℝ) ≤ 0).trans (div_nonneg hl hc.le),
      (div_le_iff₀ hc).mpr hu⟩
  · intro x hx
    exact defect_zero hc x hx (interpolate price scale gain
      (at_corners price scale gain check_off check_on) x.a x.b x.c x.d x.e x.f x.g)

end Channels
end

#print axioms Channels.resolution
