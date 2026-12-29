import FacilityClaim
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-! Weighted families of strategyproof rules. Keeping weights unnormalized
lets us add the cost bounds for several families before dividing by their
total weight. -/

noncomputable section
namespace TwoFacility.Game

variable {I C X : Type} [DecidableEq I]

/-- The weights and rules are fixed before the profile is reported.
The bound may depend on both the profile and the comparator. -/
def Bundle (G : Game I C X) (W : ℝ) (f : (I → X) → Outcome C → ℝ) : Prop :=
  ∃ (J : Type) (s : Finset J) (w : J → ℝ) (m : J → (I → X) → Outcome C),
    (∀ j ∈ s, 0 ≤ w j ∧ G.SP (m j)) ∧ (∑ j ∈ s, w j) = W ∧
    ∀ (x : I → X) (o : Outcome C), (∑ j ∈ s, w j * G.social x (m j x)) ≤ f x o

namespace Bundle

variable {G : Game I C X} {W V : ℝ} {f g : (I → X) → Outcome C → ℝ}

/-- Tag each draw by its original family so the two index sets stay disjoint. -/
theorem add (b₁ : G.Bundle W f) (b₂ : G.Bundle V g) :
    G.Bundle (W + V) (fun x o => f x o + g x o) := by
  obtain ⟨J, s, w, m, hs, hw, hm⟩ := b₁
  obtain ⟨K, t, v, k, ht, hv, hk⟩ := b₂
  refine ⟨J ⊕ K, s.disjSum t, Sum.elim w v, Sum.elim m k, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | inl j => exact hs j (Finset.inl_mem_disjSum.mp hi)
    | inr j => exact ht j (Finset.inr_mem_disjSum.mp hi)
  · rw [Finset.sum_sumElim, hw, hv]
  · intro x o
    rw [Finset.sum_disjSum]
    exact add_le_add (hm x o) (hk x o)

/-- Scaling changes only the weights of the draws. -/
theorem scale (b : G.Bundle W f) {t : ℝ} (ht : 0 ≤ t) :
    G.Bundle (t * W) (fun x o => t * f x o) := by
  obtain ⟨J, s, w, m, hs, hw, hm⟩ := b
  refine ⟨J, s, fun j => t * w j, m, ?_, ?_, ?_⟩
  · intro j hj
    exact ⟨mul_nonneg ht (hs j hj).1, (hs j hj).2⟩
  · rw [← Finset.mul_sum, hw]
  · intro x o
    calc
      _ = t * (∑ j ∈ s, w j * G.social x (m j x)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc t (w j) (G.social x (m j x))
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm x o) ht

/-- Normalize by the positive total weight. This does not require the
comparator to have positive social cost. -/
theorem finish (b : G.Bundle W f) {r : ℝ} (hW : 0 < W)
    (h : ∀ x o, f x o ≤ W * (r * G.social x o)) : G.Achieves r := by
  have hi : 0 ≤ W⁻¹ := inv_nonneg.mpr hW.le
  obtain ⟨J, s, w, m, hs, hw, hm⟩ := b.scale hi
  refine ⟨J, s, w, m, hs, hw.trans (inv_mul_cancel₀ hW.ne'), ?_⟩
  intro x o
  calc
    _ ≤ W⁻¹ * f x o := hm x o
    _ ≤ W⁻¹ * (W * (r * G.social x o)) := mul_le_mul_of_nonneg_left (h x o) hi
    _ = _ := inv_mul_cancel_left₀ hW.ne' _

end Bundle
end TwoFacility.Game
end
