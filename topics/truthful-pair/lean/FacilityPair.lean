import FacilityLoss

noncomputable section
namespace TwoFacility.Game
variable {I C X : Type} [DecidableEq I] [Fintype C] (G : Game I C X)

lemma pair_loss (x : I → X) (o : Outcome C) {i : I} (hi : i ∈ G.D) :
    G.social x (G.pairAt (x i)) + G.social x (reversePair (G.pairAt (x i))) ≤
    2 * G.social x o +
      ((4 * (G.D.card : ℝ) - 4 + 3 * G.A.card + G.B.card) * G.term x i o.val.1 +
       (4 * (G.D.card : ℝ) - 4 + G.A.card + 3 * G.B.card) * G.term x i o.val.2) := by
  let u := o.val.1
  let v := o.val.2
  let t := (G.pairAt (x i)).val.1
  let w := (G.pairAt (x i)).val.2
  have hp : G.term x i t + G.term x i w ≤ G.term x i u + G.term x i v := G.pair_le _ _
  have ht : G.dist (G.site u) (G.site t) + G.dist (G.site u) (G.site w) ≤
      3 * G.term x i u + G.term x i v := by
    linarith only [hp, G.via x i u t, G.via x i u w]
  have hw : G.dist (G.site v) (G.site t) + G.dist (G.site v) (G.site w) ≤
      G.term x i u + 3 * G.term x i v := by
    linarith only [hp, G.via x i v t, G.via x i v w]
  have hD : G.part G.D x t + G.part G.D x w ≤ G.part G.D x u + G.part G.D x v +
      ((G.D.card : ℝ) - 1) * (2 * (G.term x i u + G.term x i v)) := by
    have h := sum_except G.D (fun j => G.term x j t + G.term x j w)
      (fun j => G.term x j u + G.term x j v) 0 (2 * (G.term x i u + G.term x i v))
      hi (by simpa using hp) (by
        intro j
        linarith only [hp, G.via x i u t, G.via x i v w, G.term_change x j u t,
          G.term_change x j v w])
    simpa [part, Finset.sum_add_distrib] using h
  simp only [social_eq, reversePair]
  linarith only [hD, G.part_change G.A x u t, G.part_change G.A x u w,
    G.part_change G.B x v t, G.part_change G.B x v w,
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg G.A.card),
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg G.B.card)]

end TwoFacility.Game
end
