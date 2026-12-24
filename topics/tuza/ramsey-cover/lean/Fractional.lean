import Conflict
open scoped Classical
namespace TriangleThreshold
open Finset
noncomputable section
variable {V E : Type*} {G : Graph V E} {N t i : ℕ} {w : E → ℕ}


/-- A common cut takes care of triangles consisting of restored copies.
Two restored copies and one light copy are excluded by the conflict graph. -/
private lemma restore {I : Finset E} {C : Finset V} (hw : Weight G w N) (hi : i < 3*N)
    (ci : ∀ e ∈ I, crosses G C e) (ind : IndependentOn I (Adj G w i)) :
    Covers G (above G.edges w i \ (I \ above G.edges w (high N i))) := by
  intro e he f hf g hg T
  let B := above G.edges w i
  let H := above G.edges w (high N i)
  have aux : ∀ a ∈ G.edges, a ∉ B \ (I \ H) →
      w a ≤ high N i ∨ w a ≤ i := by
    intro a ha hn
    by_cases p : i < w a
    · left
      exact le_of_not_gt fun h => hn (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨ha,p⟩,fun u => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨ha,h⟩)⟩)
    · exact Or.inr (le_of_not_gt p)
  have rest : ∀ a ∈ G.edges, a ∉ B \ (I \ H) → i < w a → a ∈ I := by
    intro a ha hn p
    by_contra h
    exact hn (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨ha,p⟩,fun u => h (mem_sdiff.mp u).1⟩)
  by_contra! h
  have x := aux e he h.1
  have y := aux f hf h.2.1
  have z := aux g hg h.2.2
  have d := rest e he h.1
  have m := rest f hf h.2.1
  have n := rest g hg h.2.2
  have u := hw e he f hf g hg T
  unfold high at x y z
  by_cases a : i < w e
  · by_cases b : i < w f
    · by_cases c : i < w g
      · exact two_colors T (ci _ (d a)) (ci _ (m b)) (ci _ (n c))
      · exact ind _ (d a) _ (m b) ⟨g,hg,by omega,T⟩
    · exact ind _ (n (by omega)) _ (d a) ⟨f,hf,by omega,T.next.next⟩
  · exact ind _ (m (by omega)) _ (n (by omega)) ⟨e,he,by omega,T.next⟩

/-- Finite Ramsey saving for every rational fractional triangle cover,
with denominator scaled to a positive multiple of twelve. -/
theorem ramseySaving (p : 0 < N) (l : Lower G t) (hw : Weight G w N) :
    Result G t N w := by
  obtain ⟨i,hi,cost⟩ := affordable p (fun _ h => small_cover l hw h)
    (fun _ h => cut_budget l hw h)
  let B := above G.edges w i
  let H := above G.edges w (high N i)
  have sb : B ⊆ G.edges := filter_subset _ _
  obtain ⟨C,hc⟩ := cut sb
  let Q := B.filter (crosses G C)
  have sq : Q ⊆ B := filter_subset _ _
  have cq : ∀ e ∈ Q, e ∈ G.edges ∧ crosses G C e := fun e he =>
    ⟨sb (sq he),(mem_filter.mp he).2⟩
  refine ⟨Q,Subset.trans sq sb,le_trans (small_cover l hw (by omega : i < 4*N)) hc,
    Adj G w i,conflict_free hw hi cq,?_⟩
  intro I hI hA
  apply cost
  have si : I \ H ⊆ B := Subset.trans sdiff_subset (Subset.trans hI sq)
  have it := l _ (Subset.trans (show B \ (I \ H) ⊆ B from sdiff_subset) sb)
    (restore hw hi (fun e h => (cq e (hI h)).2) hA)
  rw [card_sdiff_of_subset si] at it
  have con : I ⊆ (I \ H) ∪ H := by
    intro e he
    by_cases g : e ∈ H
    · exact mem_union.mpr (Or.inr g)
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨he,g⟩))
  have u := le_trans (card_le_card con) (card_union_le _ _)
  have := card_le_card si
  change t + I.card ≤ B.card + H.card
  omega

end
end TriangleThreshold
