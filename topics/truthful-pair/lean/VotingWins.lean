import VotingCore

namespace TwoFacility.Vote

variable {I X : Type} [Fintype I] (d : X → Site → ℝ) (f : (I → X) → Site)
  (sp : ∀ (x y : I → X) (i : I), (∀ j, j ≠ i → x j = y j) → d (x i) (f x) ≤ d (x i) (f y))
  (strict : ∀ u i j, d u i = d u j → i = j)
  (rich : Rich d)

/-- There is an election choosing a even though everyone outside S
prefers b. Voters inside S are unrestricted in this definition. -/
def Wins (S : Finset I) (a b : Site) : Prop :=
  ∃ x, f x = a ∧ ∀ j, j ∉ S → d (x j) b < d (x j) a

include sp strict rich in
lemma blocks {S : Finset I} {a b : Site} (hab : a ≠ b)
    (hw : Wins d f S a b) (y : I → X) (hy : ∀ j ∈ S, d (y j) a < d (y j) b) :
    f y ≠ b := by
  classical
  intro e
  obtain ⟨x,hx,hout⟩ := hw
  obtain ⟨u,hu⟩ := first_two d rich hab
  obtain ⟨v,hv⟩ := first_two d rich hab.symm
  let z : I → X := fun j => if j ∈ S then u else v
  have ex := preserve d f sp strict x z (by
    rw [hx]
    intro i k _ hk
    have hka : k ≠ a := fun h => (ne_of_lt hk) (congrArg (d (x i)) h.symm)
    by_cases hi : i ∈ S
    · simp only [z, hi, ite_true]
      exact hu.top k hka
    · have hkb : k ≠ b := fun h => (ne_of_lt ((hout i hi).trans hk))
        (congrArg (d (x i)) h.symm)
      simp only [z, hi, ite_false]
      exact hv.2 k hkb hka)
  have ey := preserve d f sp strict y z (by
    rw [e]
    intro i k _ hk
    have hkb : k ≠ b := fun h => (ne_of_lt hk) (congrArg (d (y i)) h.symm)
    by_cases hi : i ∈ S
    · have hka : k ≠ a := fun h => (ne_of_lt ((hy i hi).trans hk))
        (congrArg (d (y i)) h.symm)
      simp only [z, hi, ite_true]
      exact hu.2 k hka hkb
    · simp only [z, hi, ite_false]
      exact hv.top k hkb)
  exact hab (hx.symm.trans (ex.symm.trans (ey.trans e)))

/- If i can force a over b, the same voter can force a over c.
Make everyone prefer b over c, so c cannot win. -/
include sp strict rich in
lemma new_opponent {a b c : Site} (ha : a ∈ Set.range f) (hb : b ∈ Set.range f)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {i : I} (hw : Wins d f {i} a b) : Wins d f {i} a c := by
  classical
  obtain ⟨u,hu,hv,hu'⟩ := rich a b c hab hbc hac
  obtain ⟨v,h₁,h₂,h₃⟩ := rich b c a hbc hac.symm hab.symm
  let x : I → X := fun j => if j = i then u else v
  have hx : x i = u := by simp [x]
  have hy (j : I) (hj : j ≠ i) : x j = v := by simp [x,hj]
  have ne := blocks d f sp strict rich hab hw x (by
    intro j hj
    rw [Finset.mem_singleton.mp hj, hx]
    exact hu)
  refine ⟨x, ?_, ?_⟩
  · by_contra h
    by_cases ec : f x = c
    · apply dominated d f sp strict rich hb x ne.symm
      intro j
      rw [ec]
      by_cases hj : j = i
      · rw [hj,hx]; exact hv
      · rw [hy j hj]; exact h₁
    · apply dominated d f sp strict rich ha x (Ne.symm h)
      intro j
      by_cases hj : j = i
      · rw [hj,hx]
        exact hu.trans (hv.trans (hu' _ h ne ec))
      · rw [hy j hj]
        exact h₃ _ ne ec h
  · intro j hj
    rw [hy j (fun e => hj (Finset.mem_singleton.mpr e))]
    exact h₂

/- Raising c ahead of a for voter i gives a win for c over b. -/
include sp strict rich in
lemma new_candidate {a b c : Site} (hc : c ∈ Set.range f)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {i : I} (hw : Wins d f {i} a b) : Wins d f {i} c b := by
  classical
  obtain ⟨u,hu,hv,hu'⟩ := rich c a b hac.symm hab hbc.symm
  obtain ⟨v,h₁,h₂,h₃⟩ := rich b c a hbc hac.symm hab.symm
  let x : I → X := fun j => if j = i then u else v
  have hx : x i = u := by simp [x]
  have hy (j : I) (hj : j ≠ i) : x j = v := by simp [x,hj]
  have ne := blocks d f sp strict rich hab hw x (by
    intro j hj
    rw [Finset.mem_singleton.mp hj, hx]
    exact hv)
  refine ⟨x, ?_, ?_⟩
  · by_contra h
    apply dominated d f sp strict rich hc x (Ne.symm h)
    intro j
    by_cases hj : j = i
    · rw [hj,hx]
      by_cases e : f x = a
      · rw [e]; exact hu
      · exact hu.trans (hv.trans (hu' _ h e ne))
    · rw [hy j hj]
      by_cases e : f x = a
      · rw [e]; exact h₂
      · exact h₂.trans (h₃ _ ne h e)
  · intro j hj
    rw [hy j (fun e => hj (Finset.mem_singleton.mpr e))]
    exact h₁

end TwoFacility.Vote
