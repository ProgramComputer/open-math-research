import FacilityStrategies

noncomputable section
namespace TwoFacility.Game

variable {I C X : Type} [DecidableEq I] (G : Game I C X)

lemma sum_except (S : Finset I) (f g : I → ℝ) (r t : ℝ) {i : I} (hi : i ∈ S)
    (h : f i ≤ g i + r) (hall : ∀ j, f j ≤ g j + r + t) :
    ∑ j ∈ S, f j ≤ ∑ j ∈ S, g j + S.card * r + (S.card - 1 : ℝ) * t := by
  have hc : 1 ≤ S.card := Finset.card_pos.mpr ⟨i,hi⟩
  have he := Finset.sum_le_sum (s := S.erase i) (fun j _ => hall j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, Finset.card_erase_of_mem hi, Nat.cast_sub hc, Nat.cast_one] at he
  linarith only [he, h, Finset.sum_erase_add _ f hi, Finset.sum_erase_add _ g hi]

lemma part_loss (S : Finset I) (x : I → X) (u w : C) (r : ℝ) {i : I} (hi : i ∈ S)
    (h : G.term x i w ≤ G.term x i u + r) :
    G.part S x w ≤ G.part S x u + S.card * r +
      (S.card - 1 : ℝ) * (2 * G.term x i u) := by
  apply sum_except S (fun j => G.term x j w) (fun j => G.term x j u) r _ hi h
  intro j
  linarith only [h, G.via x i u w, G.term_change x j u w]

def pivot (G : Game I C X) := G.B ∪ G.D

lemma pivot_card : (G.pivot.card : ℝ) = (G.B.card : ℝ) + G.D.card := by
  rw [pivot, Finset.card_union_of_disjoint G.bd, Nat.cast_add]

lemma pivot_part (x : I → X) (o : C) :
    G.part G.pivot x o = G.part G.B x o + G.part G.D x o := by
  unfold part pivot
  rw [Finset.sum_union G.bd]

lemma by_groups (x : I → X) (o : Outcome C) :
    G.social x o =
    G.part G.swapGame.pivot x o.val.1 + G.part G.pivot x o.val.2 := by
  rw [social_eq, pivot_part]
  change _ = G.part (G.A ∪ G.D) x o.val.1 + _
  unfold part
  rw [Finset.sum_union G.ad]
  ring

variable [Fintype C]

lemma serial_loss (x : I → X) (o : Outcome C) {i j : I}
    (hi : i ∈ G.A) (hj : j ∈ G.pivot) :
    G.social x (G.serialAt (x i) (x j)) ≤ G.social x o +
      2 * (((G.A.card : ℝ) + G.B.card + 2 * G.D.card - 1) * G.term x i o.val.1 +
      ((G.pivot.card : ℝ) - 1) * G.term x j o.val.2) := by
  let t := G.nearest (x i)
  let w := G.nextSite (x j) t
  have ht : G.term x i t ≤ G.term x i o.val.1 := G.nearest_le _ _
  have hw : G.term x j w ≤ G.term x j o.val.2 + 2 * G.term x i o.val.1 := by
    by_cases h : t = o.val.2
    · have h' : t ≠ o.val.1 := by rw [h]; exact o.property.symm
      have e : G.term x j w ≤ G.term x j o.val.1 := G.next_le _ _ _ h'
      have f := G.via x i t o.val.1
      rw [h] at ht f
      linarith only [e, ht, f, G.term_change x j o.val.2 o.val.1]
    · have e : G.term x j w ≤ G.term x j o.val.2 := G.next_le _ _ _ h
      linarith only [e, G.term_nonneg x i o.val.1]
  have h₁ := G.part_loss (G.A ∪ G.D) x o.val.1 t 0 (Finset.mem_union_left _ hi)
    (by simpa using ht)
  have h₂ := G.part_loss G.pivot x o.val.2 w _ hj hw
  rw [Finset.card_union_of_disjoint G.ad, Nat.cast_add] at h₁
  rw [G.by_groups, G.by_groups]
  change G.part (G.A ∪ G.D) x t + G.part G.pivot x w ≤
    G.part (G.A ∪ G.D) x o.val.1 + G.part G.pivot x o.val.2 + _
  rw [G.pivot_card] at h₂ ⊢
  linarith only [h₁, h₂]

end TwoFacility.Game
end
