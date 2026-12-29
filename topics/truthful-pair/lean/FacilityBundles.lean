import FacilityPair

noncomputable section
namespace TwoFacility.Game
variable {I C X : Type} [DecidableEq I] [Fintype C] (G : Game I C X)
set_option maxHeartbeats 700000

def serialBound (x : I → X) (o : Outcome C) :=
  (G.A.card : ℝ) * (G.B.card + (G.D.card : ℝ)) * G.social x o +
  2 * (((G.A.card : ℝ) + G.B.card + 2 * G.D.card - 1) *
    (G.B.card + (G.D.card : ℝ)) * G.part G.A x o.val.1 +
    (G.B.card + (G.D.card : ℝ) - 1) * G.A.card *
      (G.part G.B x o.val.2 + G.part G.D x o.val.2))

lemma serialBundle :
    G.Bundle ((G.A.card : ℝ) * (G.B.card + (G.D.card : ℝ))) G.serialBound := by
  refine ⟨I × I, G.A ×ˢ G.pivot, fun _ => 1, fun p x => G.serialAt (x p.1) (x p.2),
    ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    exact ⟨by norm_num, G.serial_SP _ _ hi hj⟩
  · simp [Finset.card_product, G.pivot_card]
  · intro x o
    simp only [one_mul]
    rw [Finset.sum_product]
    refine (Finset.sum_le_sum (s := G.A) fun i hi =>
      Finset.sum_le_sum (s := G.pivot) fun j hj => G.serial_loss x o hi hj).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, G.pivot_card]
    unfold serialBound
    have h := G.pivot_part x o.val.2
    unfold part at *
    rw [h]
    apply le_of_eq
    ring

def pairBound (x : I → X) (o : Outcome C) :=
  2 * (G.D.card : ℝ) * G.social x o +
  (4 * (G.D.card : ℝ) - 4 + 3 * G.A.card + G.B.card) * G.part G.D x o.val.1 +
  (4 * (G.D.card : ℝ) - 4 + G.A.card + 3 * G.B.card) * G.part G.D x o.val.2

lemma pairBundle : G.Bundle (2 * (G.D.card : ℝ)) G.pairBound := by
  refine ⟨I ⊕ I, G.D.disjSum G.D, fun _ => 1,
    Sum.elim (fun i x => G.pairAt (x i)) (fun i x => reversePair (G.pairAt (x i))),
    ?_, ?_, ?_⟩
  · intro p hp
    cases p with
    | inl i => exact ⟨by norm_num, G.pair_SP i (Finset.inl_mem_disjSum.mp hp)⟩
    | inr i => exact ⟨by norm_num, G.reverse_pair_SP i (Finset.inr_mem_disjSum.mp hp)⟩
  · rw [Finset.sum_disjSum]
    simp
    ring
  · intro x o
    rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum (s := G.D) fun i hi => G.pair_loss x o hi).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    unfold pairBound part
    apply le_of_eq
    ring

end TwoFacility.Game
end
