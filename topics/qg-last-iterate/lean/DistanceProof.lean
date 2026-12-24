import DistanceQuestion
import Solution

namespace Growth
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem lower (f : E → ℝ) (x : E) (hmin : ∃ p, ∀ y, f p ≤ f y)
    {r : ℝ} (h : ∀ p, (∀ y, f p ≤ f y) → r ≤ ‖x - p‖) :
    r ≤ distStar f x := by
  rcases hmin with ⟨p, hp⟩
  apply le_csInf (s := {t | ∃ w : E, (∀ y, f w ≤ f y) ∧ t = ‖x - w‖})
  · exact ⟨_, p, hp, rfl⟩
  · rintro t ⟨w, hw, rfl⟩
    exact h w hw

theorem equation26 : DistanceClaim := by
  intro E _ _ f L n x g u z hz hL hcv hqg h0 hs hg hx
  have hall : ∀ y p, (∀ t, f p ≤ f t) → f y - f p ≤ L / 2 * ‖y - p‖ ^ 2 := by
    intro y p hp
    have hle : distStar f y ≤ ‖y - p‖ := by
      unfold distStar
      apply csInf_le _ (show ‖y - p‖ ∈ {r | ∃ w : E, (∀ t, f w ≤ f t) ∧ r = ‖y - w‖}
                        from ⟨p, hp, rfl⟩)
      use 0
      rintro _ ⟨w, _, rfl⟩
      exact norm_nonneg _
    have hd := lower f y ⟨z, hz⟩ (r := 0) (fun _ _ => norm_nonneg _)
    rw [le_antisymm (hp z) (hz p)]
    exact (hqg y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hle 2)
      (div_nonneg hL.le zero_le_two))
  have hU := (Growth.weights u n h0 hs).1
  have hc := div_pos hL (mul_pos zero_lt_two hU)
  rw [mul_comm, ← div_le_iff₀ hc]
  apply (Real.sqrt_le_iff.mp (lower f (x 0) ⟨z, hz⟩ (r := Real.sqrt
    ((f (x n) - f z) / (L / (2 * u n)))) ?_)).2
  intro p hp
  rw [Real.sqrt_le_iff, div_le_iff₀ hc, mul_comm, le_antisymm (hz p) (hp z)]
  exact ⟨norm_nonneg _, Growth.lastIterate E f L p n u x g hL hcv hp hall h0 hs hg hx⟩

#print axioms equation26
end Growth
