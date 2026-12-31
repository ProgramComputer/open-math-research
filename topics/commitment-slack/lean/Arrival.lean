import Count

noncomputable section
open scoped Classical
namespace AdmissionClaim
variable {m : ℕ}

lemma pop_add (s : Schedule m) (e : Entry m) (y : ℝ) :
    pop (s ++ [e]) y = pop s y + mark y e := by simp [pop]

lemma load_add (s : Schedule m) (e : Entry m) :
    load (s ++ [e]) = load s + value e := by simp [load]

/-- One adaptive submission. An acceptance raises simultaneous occupancy by at
least one, possibly at a point slightly to the left. A rejection costs nothing. -/
lemma advance (A : Algorithm m) {xs : List Job} {a b y : ℝ}
    (ha : 0 ≤ a) (hab : 4 < b-a) (h : Stream xs) (he : Early xs (a+2))
    (hy : b-1 < y ∧ y ≤ b) :
    ∃ (j : Job) (z : ℝ), Stream (xs ++ [j]) ∧ Early (xs ++ [j]) (a+2) ∧
      (a+1 ≤ j.r ∧ b-a-3 ≤ j.p ∧ j.r+2*j.p ≤ j.d ∧ j.d ≤ 2*b-a) ∧
      (b-1 < z ∧ z ≤ b) ∧
      load (A.run (xs ++ [j])) + (b-a)*pop (A.run xs) y ≤
        load (A.run xs) + (b-a)*pop (A.run (xs ++ [j])) z := by
  obtain ⟨r,hr,hr₁,hr₂⟩ := later he (show a+1 < a+2 by linarith)
  obtain ⟨x,hx,hxy,hp⟩ := move (A.run xs) hy.1
  have hxb := hxy.trans_le hy.2
  let j : Job := ⟨r,x-r,2*x-r⟩
  have hj : Stream (xs ++ [j]) := grow h hr (by
    dsimp [j]
    exact ⟨by linarith,by linarith,by linarith⟩)
  have he' : Early (xs ++ [j]) (a+2) := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact he i hi
    · rw [List.mem_singleton.mp hi]
      exact hr₂
  have offer : a+1 ≤ j.r ∧ b-a-3 ≤ j.p ∧ j.r+2*j.p ≤ j.d ∧ j.d ≤ 2*b-a := by
    dsimp [j]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨_|u,hu,hf⟩ := next_decision A h hj
  · refine ⟨j,y,hj,he',offer,hy,?_⟩
    rw [hu,load_add,pop_add]
    simp [value,mark]
  change r ≤ u.start ∧ u.start+(x-r) ≤ 2*x-r at hf
  obtain ⟨f,g⟩ := hf
  rcases lt_or_ge u.start x with hux|hux
  · refine ⟨j,x,hj,he',offer,⟨hx,hxb.le⟩,?_⟩
    have live : mark x (j,some u) = 1 :=
      ite_eq_left (show u.start < x ∧ x ≤ u.start+j.p from
        ⟨hux,by dsimp [j]; linarith⟩)
    rw [hu,load_add,pop_add,live]
    have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ b-a by linarith)
    simp only [value, j]
    linarith
  · refine ⟨j,y,hj,he',offer,hy,?_⟩
    have live : mark y (j,some u) = 1 :=
      ite_eq_left (show u.start < y ∧ y ≤ u.start+j.p from
        ⟨by linarith,by dsimp [j]; linarith [hy.2]⟩)
    rw [hu,load_add,pop_add,live]
    simp only [value, j]
    linarith

end AdmissionClaim
