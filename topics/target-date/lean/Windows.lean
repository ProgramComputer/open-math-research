import Downstream

namespace TargetDate

variable {s u : State} {a b δ d t m : ℕ} {r : ℝ}

/-- Three strictly increasing releases. The second and third are
one day apart, with b the time of the third. -/
noncomputable def triple (a b : ℕ) (r : ℝ) : List Request :=
  [⟨a,r/2⟩,⟨b-1,3*r/4⟩,⟨b,1-r⟩]

noncomputable def early (s : State) (d : ℕ) (r : ℝ) : State :=
  put (put s d (r/2)) d (3*r/4)

noncomputable def online (s : State) (a b δ : ℕ) (r : ℝ) : State :=
  put (early s (a+δ) r) (b+δ) (1-r)

noncomputable def offline (u : State) (b δ : ℕ) (r : ℝ) : State :=
  put (put (put u (b+1) (r/2)) (b+δ-1) (3*r/4)) (b+1) (1-r)

/-- Every earlier date still accessible is almost full, and
precedes the next deadline. -/
noncomputable def Front (s : State) (a δ : ℕ) (r : ℝ) : Prop :=
  ∀ d, a < d → s d ≠ [] →
    d < a+δ ∧ 1-r/2 < (s d).sum ∧ (s d).sum ≤ 1

structure Bounds (a b δ : ℕ) (r : ℝ) : Prop where
  gap : a+2 ≤ b
  span : b < a+δ
  pos : 0 < r
  cap : r ≤ 1/4

theorem Front.empty (h : Front s a δ r) (p : 0 < δ) (k : a+δ ≤ d) : s d = [] := by
  by_contra ne
  exact (not_lt.mpr k) (h d (by omega) ne).1

theorem Front.blocked (h : Front s a δ r) (k : a < d)
    {x : ℝ} (l : r/2 ≤ x) : ¬ Fits s x d := by
  intro fit
  have hh := h d k fit.1
  exact no_room hh.2.2 (by linarith [hh.2.1]) fit

theorem firstChoice (h : Front s a δ r) :
    Choice δ s ⟨a,r/2⟩ (a+δ) :=
  Or.inr ⟨rfl,fun _ f => h.blocked f.1 le_rfl⟩

theorem secondChoice (p : Bounds a b δ r) (h : Front s a δ r) :
    Choice δ (put s (a+δ) (r/2)) ⟨b-1,3*r/4⟩ (a+δ) := by
  obtain ⟨g,l,hp,hk⟩ := p
  refine Or.inl ⟨?_,?_⟩
  · change Fits _ (3*r/4) _
    apply room
    · simp
    · rw [atPut,h.empty (by omega) le_rfl,List.sum_cons,List.sum_nil]
      linarith
    rw [atPut,h.empty (by omega) le_rfl,List.sum_cons,List.sum_nil]
    linarith
  intro d win f
  by_contra bad
  have ne : d ≠ a+δ := by omega
  have dh : b-1 < d := win.1
  have q : Fits s (3*r/4) d := by
    unfold Fits at *
    rw [away _ _ ne] at f
    exact f
  exact h.blocked (by omega) (by linarith) q

theorem thirdChoice (p : Bounds a b δ r) (h : Front s a δ r) :
    Choice δ (early s (a+δ) r) ⟨b,1-r⟩ (b+δ) := by
  obtain ⟨g,l,hp,hk⟩ := p
  refine Or.inr ⟨rfl,?_⟩
  intro d win
  have db : b < d := win.1
  change ¬ Fits _ (1-r) d
  by_cases ne : d = a+δ
  · subst d
    apply no_room <;>
      simp only [early,atPut,h.empty (by omega) le_rfl,List.sum_cons,List.sum_nil] <;>
      linarith
  unfold Fits early
  rw [away _ _ ne,away _ _ ne]
  exact h.blocked (by omega) (by linarith)

end TargetDate
