import Windows

namespace TargetDate

variable {s u : State} {a b δ d t m : ℕ} {r : ℝ}

theorem valid_input (p : Bounds a b δ r) (h : t ≤ a) {qs : List Request} (k : Input qs (b+1)) :
    Input (triple a b r ++ qs) t := by
  obtain ⟨g,_,l,z⟩ := p
  simp only [triple,List.cons_append,List.nil_append,Input]
  exact ⟨h,by linarith,by linarith,by omega,by linarith,by linarith,by omega,
    by linarith,by linarith,k⟩

theorem datesP (p : Bounds a b δ r) (h : Front s a δ r) {qs : List Request}
    (k : Assign δ true qs (online s a b δ r) u) :
    Assign δ true (triple a b r ++ qs) s u := by
  have g := p.gap
  have l := p.span
  simp only [triple,List.cons_append,List.nil_append]
  refine .cons (a+δ) ?_ (fun _ => firstChoice h)
    (.cons (a+δ) ?_ (fun _ => secondChoice p h)
    (.cons (b+δ) ?_ (fun _ => thirdChoice p h) k))
  all_goals simp only [Window]; omega

theorem datesO (p : Bounds a b δ r) {qs : List Request}
    (k : Assign δ false qs (offline s b δ r) u) :
    Assign δ false (triple a b r ++ qs) s u := by
  have g := p.gap
  have l := p.span
  simp only [triple,List.cons_append,List.nil_append]
  refine .cons (b+1) ?_ (by simp) (.cons (b+δ-1) ?_ (by simp)
    (.cons (b+1) ?_ (by simp) k))
  all_goals simp only [Window]; omega

theorem nextP (p : Bounds a b δ r) (h : Front s a δ r) (k : Sparse s m) :
    Sparse (online s a b δ r) (m+2) ∧ Front (online s a b δ r) (a+δ) δ (4*r) := by
  obtain ⟨g,l,hp,hk⟩ := p
  have first : s (a+δ) = [] := h.empty (by omega) le_rfl
  have last : early s (a+δ) r (b+δ) = [] := by
    unfold early
    rw [away _ _ (show b+δ ≠ a+δ by omega),away _ _ (show b+δ ≠ a+δ by omega)]
    exact h.empty (by omega) (by omega)
  have base := k.new first (show r/2 ≤ 1 by linarith)
  have pair : Sparse (early s (a+δ) r) (m+1) :=
    base.used (by simp) (by rw [atPut,first,List.sum_cons,List.sum_nil];linarith)
  refine ⟨pair.new last (by linarith),?_⟩
  intro d hd ne
  by_cases q : d = b+δ
  · subst d
    simp only [online,atPut,last,List.sum_cons,List.sum_nil]
    exact ⟨by omega,by linarith,by linarith⟩
  have e : d ≠ a+δ := by omega
  unfold online early at ne
  rw [away _ _ q,away _ _ e,away _ _ e] at ne
  exact (ne (h.empty (by omega) hd.le)).elim

end TargetDate
