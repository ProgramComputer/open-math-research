import FacilityBundles
import FacilityColumns

noncomputable section
namespace TwoFacility.Game
variable {I C X : Type} [DecidableEq I] [Fintype C] (G : Game I C X)

set_option maxHeartbeats 1500000

private def rateS (a b c : ℝ) := 4 * (a + 2 * c) / (b + c)
private def rateP (a b c : ℝ) := (3 / 2) * (a + b + 5 * c + 4)

private lemma scale_serial (a b c S U V Z : ℝ) (hp : 0 < b + c) :
    rateS a b c * (a * (b + c) * S +
    2 * ((a + b + 2 * c - 1) * (b + c) * U + (b + c - 1) * a * (V + Z))) =
    serialWeight a c * S + 2 * (4 * (a + 2 * c) * (a + b + 2 * c - 1) * U +
    serialWeight a c * ((b + c - 1) / (b + c)) * (V + Z)) := by
  unfold rateS serialWeight
  field_simp

private lemma mass_eq (a b c : ℝ) (ha : 0 < a + c) (hb : 0 < b + c) :
    rateS a b c * (a * (b + c)) + rateS b a c * (b * (a + c)) +
    rateP a b c * (2 * c) = mass a b c := by
  unfold rateS rateP mass serialWeight pairWeight
  field_simp
  ring

private lemma combine_four (a b c S U V Z T L : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hz : 0 ≤ Z) (ht : 0 ≤ T) (hs : S = U + V + Z + T)
    (hx : singletonCol a b c ≤ L * mass a b c ∧ doubleCol a b c ≤ L * mass a b c)
    (hy : singletonCol b a c ≤ L * mass b a c ∧ doubleCol b a c ≤ L * mass b a c) :
    (serialWeight a c * S + 2 * (4 * (a + 2 * c) * (a + b + 2 * c - 1) * U +
      serialWeight a c * ((b + c - 1) / (b + c)) * (V + T))) +
    (serialWeight b c * S + 2 * (4 * (b + 2 * c) * (b + a + 2 * c - 1) * V +
      serialWeight b c * ((a + c - 1) / (a + c)) * (U + Z))) +
    rateP a b c * (2 * c * S + (4 * c - 4 + 3 * a + b) * Z +
      (4 * c - 4 + a + 3 * b) * T) ≤ mass a b c * ((1 + 2 * L) * S) := by
  have hm : mass b a c = mass a b c := by unfold mass; rw [add_comm b a, add_comm (serialWeight b c)]
  rw [hm] at hy
  subst S
  have h1 := mul_le_mul_of_nonneg_right hx.1 hu
  have h2 := mul_le_mul_of_nonneg_right hy.1 hv
  have h3 := mul_le_mul_of_nonneg_right hx.2 hz
  have h4 := mul_le_mul_of_nonneg_right hy.2 ht
  simp only [singletonCol, doubleCol, mass, pairWeight, rateP] at h1 h2 h3 h4 ⊢
  linarith only [h1, h2, h3, h4]

theorem upper_mixed (hn : 3 ≤ G.pop) (hc : 1 ≤ G.D.card) :
    G.Achieves (factor G.pop) := by
  let a := (G.A.card : ℝ)
  let b := (G.B.card : ℝ)
  let c := (G.D.card : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hp : 0 < c := by unfold c; exact_mod_cast hc
  have ha' : 0 < a + c := by positivity
  have hb' : 0 < b + c := by positivity
  have hs := G.serialBundle.scale (t := rateS a b c) (by unfold rateS; positivity)
  have ht := (G.bundle_swap G.swapGame.serialBundle).scale (t := rateS b a c)
    (by unfold rateS; positivity)
  have hu := G.pairBundle.scale (t := rateP a b c) (by unfold rateP; positivity)
  refine ((hs.add ht).add hu).finish ?_ ?_
  · change 0 < rateS a b c * (a * (b + c)) + rateS b a c * (b * (a + c)) +
      rateP a b c * (2 * c)
    rw [mass_eq _ _ _ ha' hb']
    unfold mass serialWeight pairWeight
    positivity
  · intro x o
    unfold serialBound pairBound
    rw [G.swap_social]
    change rateS a b c * (a * (b + c) * G.social x o + 2 * ((a + b + 2 * c - 1) *
      (b + c) * G.part G.A x o.val.1 + (b + c - 1) * a *
      (G.part G.B x o.val.2 + G.part G.D x o.val.2))) +
      rateS b a c * (b * (a + c) * G.social x o + 2 * ((b + a + 2 * c - 1) *
      (a + c) * G.part G.B x o.val.2 + (a + c - 1) * b *
      (G.part G.A x o.val.1 + G.part G.D x o.val.1))) +
      rateP a b c * (2 * c * G.social x o +
        (4*c - 4 + 3*a + b) * G.part G.D x o.val.1 +
        (4*c - 4 + a + 3*b) * G.part G.D x o.val.2) ≤
      (rateS a b c * (a * (b + c)) + rateS b a c * (b * (a + c)) +
      rateP a b c * (2 * c)) * (factor G.pop * G.social x o)
    rw [scale_serial _ _ _ _ _ _ _ hb', scale_serial _ _ _ _ _ _ _ ha', mass_eq _ _ _ ha' hb']
    exact combine_four a b c _ _ _ _ _ (halfFactor G.pop) (G.part_nonneg _ _ _)
      (G.part_nonneg _ _ _) (G.part_nonneg _ _ _) (G.part_nonneg _ _ _) (G.social_eq x o)
      (column_bounds _ _ _ _ hc hn rfl)
      (column_bounds G.B.card G.A.card G.D.card G.pop hc hn (by unfold pop; omega))

end TwoFacility.Game
end
