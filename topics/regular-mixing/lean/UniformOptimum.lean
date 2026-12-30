import Reorder
import CompareRegular

namespace Mixing

/-- Uniform optimality for arbitrary reward vectors and both signs of
the contraction slopes. -/
theorem regularOptimum : Claim := by
  intro D hd
  obtain ⟨w, g, hw, h⟩ := base_wins hd
  have hr : Regular w := by
    obtain ⟨t, ht, ht', he⟩ := hw
    rw [he]
    exact regular_mech ht ht'
  have hs : 0 ≤ sensitivity D := by
    have hm : max |slope (D true)| |slope (D false)| < 1 :=
      max_lt (hd true).2.2.2.2 (hd false).2.2.2.2
    exact div_nonneg (le_max_of_le_left (abs_nonneg _)) (sub_nonneg.mpr hm.le)
  refine ⟨w, g, hr, hw, fun ε hε => ?_⟩
  obtain ⟨C, hc⟩ := h ε hε
  refine ⟨C+sensitivity D, fun p hp hp' n => ?_⟩
  have he (v : Policy) : |total D v 0 n-total D v p n| ≤ sensitivity D := by
    apply (cost_distance hd v n 0 p).trans
    rw [zero_sub, abs_neg, abs_of_nonneg hp]
    exact mul_le_of_le_one_right hs hp'
  obtain ⟨hl, hu⟩ := hc n
  unfold scores at hl hu
  constructor
  · linarith [(abs_le.mp (he w)).2]
  · intro v
    linarith [hu v, (abs_le.mp (he v)).1]

end Mixing

/-- The exported theorem uses the separate statement with full stochastic
kernels, integer floor differences and sums over every contiguous block. -/
theorem IndependentRegular.resolution : IndependentRegular.Claim :=
  IndependentRegular.asSpecified Mixing.regularOptimum

#print axioms Mixing.regularOptimum
#print axioms IndependentRegular.resolution
