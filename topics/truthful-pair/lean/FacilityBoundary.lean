import FacilitySingles

noncomputable section
namespace TwoFacility.Game
variable {I C X : Type} [DecidableEq I] (G : Game I C X)

lemma achieve_swap {r : ℝ} (h : G.swapGame.Achieves r) : G.Achieves r := by
  have hb : G.swapGame.Bundle 1 (fun x o => r * G.swapGame.social x o) := h
  refine (G.bundle_swap hb).finish (by norm_num) ?_
  intro x o
  rw [G.swap_social, one_mul]
  exact le_rfl

variable [Fintype C]

lemma all_A (hb : G.B = ∅) (hd : G.D = ∅) (hn : 2 ≤ G.pop) :
    G.Achieves (factor G.pop) := by
  have he : G.pop = G.A.card := by simp [pop, hb, hd]
  have hc : 0 < (G.A.card : ℝ) := by exact_mod_cast (show 0 < G.A.card by omega)
  have hsocial (x : I → X) (o : Outcome C) : G.social x o = G.part G.A x o.val.1 := by
    simp [social_eq, part, hb, hd]
  have h : G.Bundle (G.A.card : ℝ) (fun x o =>
      (G.A.card : ℝ) * G.social x o + ((G.A.card : ℝ) - 1) * (2 * G.social x o)) := by
    refine ⟨I, G.A, fun _ => 1, fun i x => G.pairAt (x i), ?_, ?_, ?_⟩
    · exact fun i hi => ⟨by norm_num, G.first_SP i hi⟩
    · simp
    · intro x o
      simp only [one_mul, hsocial]
      have hlocal (i : I) (hi : i ∈ G.A) :
          G.part G.A x (G.pairAt (x i)).val.1 ≤ G.part G.A x o.val.1 +
          ((G.A.card : ℝ) - 1) * (2 * G.term x i o.val.1) := by
        have h' := G.part_loss G.A x o.val.1 (G.pairAt (x i)).val.1 0 hi (by
          rw [add_zero]
          exact G.nearest_le _ _)
        simpa using h'
      refine (Finset.sum_le_sum hlocal).trans ?_
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      exact le_rfl
  refine h.finish hc ?_
  intro x o
  have hl := one_rate hn
  rw [he] at hl ⊢
  unfold factor
  linarith only [mul_le_mul_of_nonneg_right hl (G.social_nonneg x o)]

lemma all_D (ha : G.A = ∅) (hb : G.B = ∅) (hn : 2 ≤ G.pop) :
    G.Achieves (factor G.pop) := by
  have he : G.pop = G.D.card := by simp [pop, ha, hb]
  have hc : 0 < (G.D.card : ℝ) := by exact_mod_cast (show 0 < G.D.card by omega)
  refine G.pairBundle.finish (by positivity) ?_
  intro x o
  have hl := one_rate hn
  rw [he] at hl ⊢
  have hsocial : G.social x o = G.part G.D x o.val.1 + G.part G.D x o.val.2 := by
    simp [social_eq, part, ha, hb]
  unfold pairBound factor
  have h := mul_le_mul_of_nonneg_right hl (G.social_nonneg x o)
  rw [hsocial] at h ⊢
  simp only [ha, hb, Finset.card_empty, Nat.cast_zero]
  linarith only [h]

end TwoFacility.Game
end
