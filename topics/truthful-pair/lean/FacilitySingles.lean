import FacilityBundles

noncomputable section
namespace TwoFacility

lemma one_rate {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) - 1 ≤ halfFactor n * n := by
  have hp := high_low_pos hn
  have hs : ((n : ℝ) = high n + low n) := (high_add_low n).symm
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have h : 0 ≤ high n * low n := by unfold high low; positivity
  have he : (n : ℝ) ^ 2 = (high n + low n) ^ 2 := by rw [hs]
  unfold halfFactor
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hn') h, he]

lemma balanced_prod (a b n : ℕ) (he : n = a + b) :
    (a : ℝ) * b ≤ high n * low n := by
  have hh : (high n + low n) ^ 2 = (a + (b : ℝ)) ^ 2 := by
    rw [high_add_low, he, Nat.cast_add]
  by_cases e : a = b
  · have eh : (n + 1) / 2 = a := by omega
    have el : n / 2 = b := by omega
    unfold high low
    rw [eh, el]
  have h : (1 : ℝ) ≤ ((a : ℝ) - b) ^ 2 := by
    rcases lt_or_gt_of_ne e with h | h
    · have t : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
      nlinarith
    · have t : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
      nlinarith
  linarith only [h, hh, high_low_sq n]

lemma single_rate (a b n : ℕ) (hn : 2 ≤ n) (he : n = a + b) :
    (a : ℝ)^2 + (b : ℝ)^2 + (a : ℝ) * b - ((a : ℝ) + b) ≤
    halfFactor n * ((a : ℝ)^2 + (b : ℝ)^2) := by
  have hp := high_low_pos hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hab : (a : ℝ) + b = (n : ℝ) := by rw [he, Nat.cast_add]
  have hab' : (a : ℝ)^2 + (b : ℝ)^2 = (n : ℝ)^2 - 2 * (a : ℝ)*b := by
    rw [← hab]; ring
  have hhl : high n ^ 2 + low n ^ 2 = (n : ℝ)^2 - 2 * high n * low n := by
    nlinarith only [congrArg (fun t : ℝ => t ^ 2) (high_add_low n)]
  have hnn : 0 ≤ (n : ℝ)^2 - 2 * n := by nlinarith
  have hinge := mul_nonneg hnn (sub_nonneg.mpr (balanced_prod a b n he))
  unfold halfFactor
  rw [hab, hab']
  field_simp
  rw [hhl]
  linarith only [hinge]

namespace Game
variable {I C X : Type} [DecidableEq I] [Fintype C] (G : Game I C X)
set_option maxHeartbeats 900000

private def priority (a b : ℝ) := a^2 - a + b

private lemma serial_arithmetic (a b X Y S L : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : S = X + Y) (hp : 0 ≤ S) (hl : a^2 + b^2 + a*b - (a+b) ≤ L * (a^2+b^2)) :
    priority a b * (a*b*S + 2*((a+b-1)*b*X + (b-1)*a*Y)) +
    priority b a * (b*a*S + 2*((b+a-1)*a*Y + (a-1)*b*X)) ≤
    (priority a b * (a*b) + priority b a * (b*a)) * ((1 + 2 * L) * S) := by
  have h := mul_le_mul_of_nonneg_left hl (mul_nonneg (mul_nonneg ha hb) hp)
  subst S
  unfold priority
  linarith only [h]

theorem upper_singles (ha : 1 ≤ G.A.card) (hb : 1 ≤ G.B.card) (hd : G.D = ∅) :
    G.Achieves (factor G.pop) := by
  let a := (G.A.card : ℝ)
  let b := (G.B.card : ℝ)
  have ha' : 1 ≤ a := by unfold a; exact_mod_cast ha
  have hb' : 1 ≤ b := by unfold b; exact_mod_cast hb
  have hp : 0 < priority a b := by unfold priority; nlinarith
  have hq : 0 < priority b a := by unfold priority; nlinarith
  have h := (G.serialBundle.scale hp.le).add ((G.bundle_swap G.swapGame.serialBundle).scale hq.le)
  have hd' (x : I → X) (u : C) : G.part G.D x u = 0 := by simp [part, hd]
  have hw : G.pop = G.A.card + G.B.card := by simp [pop, hd]
  refine h.finish ?_ ?_
  · change 0 < priority a b * (a * (b + (G.D.card : ℝ))) +
      priority b a * (b * (a + (G.D.card : ℝ)))
    have haa : 0 < a := by linarith
    have hbb : 0 < b := by linarith
    positivity
  · intro x o
    unfold serialBound
    rw [G.swap_social]
    simp only [swapGame, reversePair, hd, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero,
      part, term, Finset.sum_empty, factor]
    refine serial_arithmetic a b (G.part G.A x o.val.1) (G.part G.B x o.val.2)
      (G.social x o) (halfFactor G.pop) (by linarith) (by linarith) ?_ (G.social_nonneg x o)
      (single_rate _ _ _ (by omega) hw)
    rw [G.social_eq, hd', hd', add_zero, add_zero]

end Game
end TwoFacility
end
