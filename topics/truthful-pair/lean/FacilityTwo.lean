import FacilityStrategies

noncomputable section
namespace TwoFacility.Game
variable {I C X : Type} [DecidableEq I] (G : Game I C X)

def preferFirst (v : X) (o : Outcome C) : Outcome C :=
  if G.dist v (G.site o.val.1) ≤ G.dist v (G.site o.val.2) then o else reversePair o

lemma prefer_near (v : X) (o : Outcome C) :
    G.dist v (G.site (G.preferFirst v o).val.1) ≤ G.dist v (G.site o.val.1) ∧
    G.dist v (G.site (G.preferFirst v o).val.1) ≤ G.dist v (G.site o.val.2) := by
  unfold preferFirst
  split
  · exact ⟨le_rfl, by assumption⟩
  · exact ⟨le_of_not_ge (by assumption), le_rfl⟩

lemma prefer_total (v w : X) (o : Outcome C) :
    G.dist w (G.site (G.preferFirst v o).val.1) + G.dist w (G.site (G.preferFirst v o).val.2)
      = G.dist w (G.site o.val.1) + G.dist w (G.site o.val.2) := by
  unfold preferFirst
  split
  · rfl
  · exact add_comm _ _

variable [Fintype C]

lemma two_SP {i j : I} (hi : i ∈ G.A) (hj : j ∈ G.D) :
    G.SP (fun x => G.preferFirst (x i) (G.pairAt (x j))) := by
  intro x y k h
  dsimp only
  by_cases hkj : j = k
  · subst k
    rw [G.at_D hj, G.at_D hj, G.prefer_total, G.prefer_total]
    exact G.pair_le _ _
  rw [h j hkj]
  by_cases hki : i = k
  · subst k
    rw [G.at_A hi, G.at_A hi]
    have hp := G.prefer_near (x i) (G.pairAt (y j))
    have hcases : G.preferFirst (y i) (G.pairAt (y j)) = G.pairAt (y j) ∨
        G.preferFirst (y i) (G.pairAt (y j)) = reversePair (G.pairAt (y j)) := by
      unfold preferFirst
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with he | he
    · rw [he]; exact hp.1
    · rw [he]; exact hp.2
  rw [h i hki]

lemma mixed_two {i j : I} (ha : G.A = {i}) (hb : G.B = ∅) (hd : G.D = {j}) :
    G.Achieves (factor G.pop) := by
  refine ⟨Unit, {()}, fun _ => 1, fun _ x => G.preferFirst (x i) (G.pairAt (x j)),
    fun _ _ => ⟨by norm_num, G.two_SP (by simp [ha]) (by simp [hd])⟩, by simp, ?_⟩
  intro x o
  have h2 : factor G.pop = 2 := by norm_num [pop, ha, hb, hd, factor, halfFactor, high, low]
  have hw : G.dist (x i) (G.site (G.preferFirst (x i) (G.pairAt (x j))).val.1) ≤
      G.dist (x i) (G.site o.val.1) + G.dist (x j) (G.site o.val.1) +
        G.dist (x j) (G.site o.val.2) := by
    refine (G.prefer_near (x i) (G.pairAt (x j))).1.trans ?_
    change G.dist (x i) (G.site (G.nearest (x j))) ≤ _
    have h := G.tri (x i) (G.site o.val.1) (G.site (G.nearest (x j)))
    have h' := G.tri (G.site o.val.1) (x j) (G.site (G.nearest (x j)))
    rw [G.symm (G.site o.val.1) (x j)] at h'
    linarith only [h, h', G.nearest_le (x j) o.val.2]
  simp only [Finset.sum_singleton, one_mul, h2, social, ha, hb, hd, Finset.sum_empty, add_zero]
  linarith only [hw, G.prefer_total (x i) (x j) (G.pairAt (x j)), G.pair_le (x j) o,
    G.nd (x i) (G.site o.val.1)]

end TwoFacility.Game
end
