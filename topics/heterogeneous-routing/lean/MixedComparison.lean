import MixedBand

/-!
Compare any equilibrium with balanced aggregate loads for the same total.
Order links by their actual unit prices at the original equilibrium.
Average individual marginal cost follows this order. Social marginal cost
reverses it on used links. This version also handles changes of support.
-/

open Finset
noncomputable section
namespace Mixed
variable {k n : ℕ} {f g : Fin n → ℝ → ℝ}
variable {X : Fin k → Fin n → ℝ} {x y : Fin n → ℝ}

private lemma crossing (hk : 1 ≤ k) (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j)
    (hm : Marginal f g X) (hy : ∀ j, 0 ≤ y j) (hb : Balanced k f g y)
    (i j : Fin n) (hi : load X i < y i) (hj : y j < load X j) :
    social f g j (load X j) ≤ social f g i (load X i) := by
  have hc := ((avg_inc k hf i (load_nn hx i) (hy i) hi).trans_le
    (hb i j ((load_nn hx i).trans_lt hi))).trans
    (avg_inc k hf j (hy j) (load_nn hx j) hj)
  have hp : f i (load X i) < f j (load X j) := by
    by_contra! h
    exact hc.not_ge (avg_order hk hf hx hm h)
  exact social_reverse hf hx hm hp.le ((hy j).trans_lt hj)

/-- Conservation permits a common linear price for all changes in load. -/
private lemma linear_price (p : Fin n → ℝ) (he : (∑ i, x i) = ∑ i, y i)
    (hd : ∃ j, y j < x j)
    (ho : ∀ i j, x i < y i → y j < x j → p j ≤ p i) :
    0 ≤ ∑ i, p i * (y i - x i) := by
  obtain ⟨j, hj⟩ := hd
  let s := univ.filter fun i => y i < x i
  obtain ⟨a, ha, hm⟩ := exists_max_image s p ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  have ha' := (mem_filter.mp ha).2
  have hc (i : Fin n) : p a * (y i - x i) ≤ p i * (y i - x i) := by
    rcases lt_trichotomy (x i) (y i) with h | h | h
    · exact mul_le_mul_of_nonneg_right (ho i a h ha') (sub_nonneg.mpr h.le)
    · simp [h]
    · exact mul_le_mul_of_nonpos_right (hm i (mem_filter.mpr ⟨mem_univ _, h⟩))
        (sub_nonpos.mpr h.le)
  have h := sum_le_sum (s := univ) (fun i _ => hc i)
  rwa [← mul_sum, sum_sub_distrib, he, sub_self, mul_zero] at h

private lemma strict_tangent (hf : Regular f g) (i : Fin n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    a * f i a + social f g i a * (b-a) < b * f i b := by
  have h : 0 < (b-a) * (f i b - f i a) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (hf.inc i ha hb h))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (hf.inc i hb ha h))
  unfold social
  linarith only [h, mul_le_mul_of_nonneg_left (hf.support i ha hb) ha]

/-- Every change in aggregate loads from a Nash profile to balanced loads
of the same total strictly raises social cost. -/
theorem strict_comparison (hk : 1 ≤ k) (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j)
    (hm : Marginal f g X) (hy : ∀ j, 0 ≤ y j) (hb : Balanced k f g y)
    (he : (∑ i, load X i) = ∑ i, y i) (hne : load X ≠ y) :
    cost f (load X) < cost f y := by
  have hd : ∃ j, y j < load X j := by
    by_contra! h
    apply hne
    funext i
    exact (h i).eq_of_not_lt fun hi => he.not_lt (sum_lt_sum (fun j _ => h j) ⟨i, mem_univ i, hi⟩)
  have hlin := linear_price (fun i => social f g i (load X i)) he hd (crossing hk hf hx hm hy hb)
  obtain ⟨j, hj⟩ := hd
  calc
    cost f (load X) ≤ ∑ i, (load X i * f i (load X i) +
        social f g i (load X i) * (y i - load X i)) := by
      rw [sum_add_distrib]
      exact le_add_of_nonneg_right hlin
    _ < cost f y := by
      refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j,
        strict_tangent hf j (load_nn hx j) (hy j) hj.ne'⟩
      rcases eq_or_ne (load X i) (y i) with h | h
      · simp [h]
      exact (strict_tangent hf i (load_nn hx i) (hy i) h).le

end Mixed
