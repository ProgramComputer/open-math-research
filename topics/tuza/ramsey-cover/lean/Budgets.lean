import Account
open scoped Classical
namespace TriangleThreshold
open Finset
noncomputable section
variable {V E : Type*} {G : Graph V E} {N t i : ℕ} {w : E → ℕ}


lemma small_cover (l : Lower G t) (hw : Weight G w N) (hi : i < 4*N) :
    t ≤ (above G.edges w i).card := by
  apply l _ (filter_subset _ _)
  intro e he f hf g hg h
  have tri := hw e he f hf g hg h
  simp only [mem_filter, he, hf, hg, true_and]
  omega

lemma cut_budget (l : Lower G t) (hw : Weight G w N) (hi : i < 4*N) :
    2 * t ≤ (above G.edges w i).card + (above G.edges w (mid N i)).card := by
  let B := above G.edges w i
  let H := above G.edges w (mid N i)
  have sb : B ⊆ G.edges := filter_subset _ _
  have sh : H ⊆ B := by
    intro e he
    obtain ⟨h,g⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h, by unfold mid at g; omega⟩
  have sub : B \ H ⊆ G.edges := Subset.trans sdiff_subset sb
  obtain ⟨C,hc⟩ := cut sub
  let M := (B \ H).filter (crosses G C)
  have sm : M ⊆ B := Subset.trans (filter_subset _ _) sdiff_subset
  have aux : ∀ e ∈ G.edges, e ∉ B \ M →
      w e ≤ mid N i ∧ (i < w e → crosses G C e) := by
    intro e he hn
    by_cases u : i < w e
    · have b : e ∈ B := mem_filter.mpr ⟨he,u⟩
      have m : e ∈ M := Classical.byContradiction fun h => hn (mem_sdiff.mpr ⟨b,h⟩)
      obtain ⟨a,q⟩ := mem_filter.mp m
      exact ⟨le_of_not_gt (fun h => (mem_sdiff.mp a).2 (mem_filter.mpr ⟨he,h⟩)), fun _ => q⟩
    · exact ⟨by unfold mid; omega, fun h => False.elim (u h)⟩
  have bl : t ≤ (B \ M).card := by
    apply l _ (Subset.trans sdiff_subset sb)
    intro e he f hf g hg T
    by_contra! fail
    obtain ⟨a,x⟩ := aux e he fail.1
    obtain ⟨b,y⟩ := aux f hf fail.2.1
    obtain ⟨c,z⟩ := aux g hg fail.2.2
    have u := hw e he f hf g hg T
    unfold mid at a b c
    exact two_colors T (x (by omega)) (y (by omega)) (z (by omega))
  change 2*t ≤ B.card + H.card
  change (B \ H).card ≤ 2*M.card at hc
  rw [card_sdiff_of_subset sh] at hc
  rw [card_sdiff_of_subset sm] at bl
  have := card_le_card sm
  omega

end
end TriangleThreshold
