import VotingWins

/-! A voter who can win a binary contest. The proof uses only strict reports
on a metric domain rich enough to realize every ordered top three. -/

namespace TwoFacility.Vote

variable {I X : Type} [Fintype I] (d : X → Site → ℝ) (f : (I → X) → Site)
  (sp : ∀ (x y : I → X) (i : I), (∀ j, j ≠ i → x j = y j) → d (x i) (f x) ≤ d (x i) (f y))
  (strict : ∀ u i j, d u i = d u j → i = j)

/- Remove one voter. The three rankings force either an immediate singleton
win or a win by the smaller coalition with the same opponent. -/
include sp strict in
lemma reduce (rich : Rich d) (b : Site) (hb : b ∈ Set.range f)
    (S : Finset I) (a c : Site) (ha : a ∈ Set.range f) (hc : c ∈ Set.range f)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hw : Wins d f S a b) :
    ∃ i : I, Wins d f {i} a b := by
  classical
  induction S using Finset.induction_on generalizing a c with
  | empty =>
    obtain ⟨x,hx,hn⟩ := hw
    exact False.elim (dominated d f sp strict rich hb x
      (by rw [hx]; exact hab.symm) (by rw [hx]; exact fun j => hn j (by simp)))
  | @insert i s hi ih =>
    obtain ⟨u,h₁,h₂,h₃⟩ := rich a b c hab hbc hac
    obtain ⟨v,k₁,k₂,k₃⟩ := rich c a b hac.symm hab hbc.symm
    obtain ⟨w,r₁,r₂,r₃⟩ := rich b c a hbc hac.symm hab.symm
    let x : I → X := fun j => if j = i then u else if j ∈ s then v else w
    have hxi : x i = u := by simp [x]
    have hxs (j : I) (hj : j ∈ s) : x j = v := by
      have h : j ≠ i := fun e => hi (e ▸ hj)
      simp [x, h, hj]
    have hxo (j : I) (hji : j ≠ i) (hj : j ∉ s) : x j = w := by simp [x,hji,hj]
    have hnb := blocks d f sp strict rich hab hw x (by
      intro j hj
      rcases Finset.mem_insert.mp hj with h|h
      · rw [h, hxi]; exact h₁
      · rw [hxs j h]; exact k₂)
    by_cases ea : f x = a
    · refine ⟨i, new_opponent d f sp strict rich ha hc hac hbc.symm hab ?_⟩
      refine ⟨x,ea,?_⟩
      intro j hj
      have hji : j ≠ i := fun e => hj (Finset.mem_singleton.mpr e)
      by_cases hjs : j ∈ s
      · rw [hxs j hjs]; exact k₁
      · rw [hxo j hji hjs]; exact r₂
    by_cases ec : f x = c
    · have hsm : Wins d f s c b := by
        refine ⟨x,ec,?_⟩
        intro j hj
        by_cases hji : j = i
        · rw [hji,hxi]; exact h₂
        · rw [hxo j hji hj]; exact r₁
      obtain ⟨k,hk⟩ := ih c a hc ha hbc.symm hab.symm hac.symm hsm
      exact ⟨k, new_candidate d f sp strict rich ha hbc.symm hab.symm hac.symm hk⟩
    exfalso
    apply dominated d f sp strict rich ha x (Ne.symm ea)
    intro j
    by_cases hji : j = i
    · rw [hji,hxi]
      exact h₁.trans (h₂.trans (h₃ _ ea hnb ec))
    by_cases hjs : j ∈ s
    · rw [hxs j hjs]
      exact k₂.trans (k₃ _ ec ea hnb)
    · rw [hxo j hji hjs]
      exact r₃ _ hnb ec ea

include sp strict in
theorem decisive (rich : Rich d)
    (a b : Site) (ha : a ∈ Set.range f) (hb : b ∈ Set.range f) (hab : a ≠ b)
    (third : ∃ c, c ∈ Set.range f ∧ c ≠ a ∧ c ≠ b) :
    ∃ i : I, ∀ x : I → X,
      (∀ k, k ∈ Set.range f → k ≠ a → d (x i) a < d (x i) k) →
      (∀ j, j ≠ i → ∀ k, k ∈ Set.range f → k ≠ a → k ≠ b → d (x j) a < d (x j) k) →
      f x = a := by
  classical
  obtain ⟨c, hc, hca, hcb⟩ := third
  obtain ⟨y,hy⟩ := (show ∃ y, f y = a from ha)
  have hw : Wins d f Finset.univ a b := ⟨y,hy, by simp⟩
  obtain ⟨i,hi⟩ := reduce d f sp strict rich b hb Finset.univ a c ha hc hab hcb.symm hca.symm hw
  refine ⟨i,?_⟩
  intro x htop hrest
  have hnb := blocks d f sp strict rich hab hi x (by
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact htop b hb hab.symm)
  by_contra he
  apply dominated d f sp strict rich ha x (Ne.symm he)
  intro j
  by_cases hji : j = i
  · rw [hji]; exact htop (f x) ⟨x,rfl⟩ he
  · exact hrest j hji (f x) ⟨x,rfl⟩ he hnb

end TwoFacility.Vote
