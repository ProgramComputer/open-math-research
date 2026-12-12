import MarkedCuts
import MarkedAdvance

namespace LadderMark

open Six

theorem mem_insertIf {e f : Edge} {A : Piece} {take : Bool} :
    e ∈ insertIf f A take ↔ (take = true ∧ e = f) ∨ e ∈ A := by
  cases take <;> simp [insertIf]

theorem grid_edge_kind {e : Edge} {n : ℕ} (he : e ∈ grid n) :
    e = rung e.1.1 ∨ e = rail e.1.1 e.1.2 := by
  induction n with
  | zero => simp [grid] at he
  | succ n ih =>
    cases n with
    | zero =>
      simp [grid] at he
      subst e
      exact Or.inl rfl
    | succ n =>
      simp only [grid, Finset.mem_insert] at he
      rcases he with rfl|rfl|rfl|he
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact ih he

theorem rung_mem_grid {j n : ℕ} (hj : j < n) : rung j ∈ grid n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have h : j = 0 := by omega
      subst j
      simp [grid]
    | succ n =>
      simp only [grid, Finset.mem_insert]
      by_cases h : j = n+1
      · exact Or.inl (congrArg rung h)
      · exact Or.inr (Or.inr (Or.inr (ih (by omega))))

theorem rail_mem_grid {j n : ℕ} (hj : j+1 < n) (r : Bool) : rail j r ∈ grid n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [grid, Finset.mem_insert]
      by_cases h : j = n
      · subst j
        cases r
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (ih (by omega))))

theorem prefix_subset_grid {A : Piece} {N n : ℕ} (hA : A ⊆ grid N) :
    prefixEdges A n ⊆ grid (n+1) := by
  intro e he
  have ⟨ha,hx,hy⟩ := mem_prefixEdges.mp he
  rcases grid_edge_kind (hA ha) with h | h
  · exact h.symm ▸ rung_mem_grid (Nat.lt_succ_of_le hx)
  · have hy' : e.1.1 + 1 ≤ n := by
      have heq := congrArg (fun z : Edge => z.2.1) h
      change e.2.1 = e.1.1 + 1 at heq
      omega
    exact h.symm ▸ rail_mem_grid (Nat.lt_succ_of_le hy') e.1.2

def choiceAt (A : Piece) (n : ℕ) : Choice :=
  (decide (rail n false ∈ A), decide (rail n true ∈ A), decide (rung (n+1) ∈ A))

theorem prefixEdges_idem {A : Piece} {n m : ℕ} (h : n ≤ m) :
    prefixEdges (prefixEdges A m) n = prefixEdges A n := by
  ext e
  simp only [mem_prefixEdges]
  constructor
  · exact fun ⟨⟨ha,_,_⟩,hx,hy⟩ => ⟨ha,hx,hy⟩
  · exact fun ⟨ha,hx,hy⟩ => ⟨⟨ha,hx.trans h,hy.trans h⟩,hx,hy⟩

/-- The original edges have an unambiguous reading order. At each stage
the two rails and rung, and the previous prefix, recover the next prefix. -/
theorem prefix_append_choice {A : Piece} {N n : ℕ} (hA : A ⊆ grid N) :
    (choiceAt A n).append n (prefixEdges A n) = prefixEdges A (n+1) := by
  have hc (e : Edge) (he : e ∈ A) (h : e.1.1 ≤ n) (h' : e.2.1 ≤ n) :
      e ∈ prefixEdges A (n+1) :=
    mem_prefixEdges.mpr ⟨he, h.trans (Nat.le_succ _), h'.trans (Nat.le_succ _)⟩
  ext e
  simp only [Choice.append, mem_insertIf, choiceAt, decide_eq_true_eq, mem_prefixEdges]
  constructor
  · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,h₁,h₂⟩)
    · exact ⟨h,by simp [rung],by simp [rung]⟩
    · exact ⟨h,by simp [rail],by simp [rail]⟩
    · exact ⟨h,by simp [rail],by simp [rail]⟩
    · exact mem_prefixEdges.mp (hc e h h₁ h₂)
  · rintro ⟨h,h₁,h₂⟩
    have hs := grid_edge_column_step (hA h)
    by_cases hle : e.2.1 ≤ n
    · exact Or.inr (Or.inr (Or.inr ⟨h,hs.1.trans hle,hle⟩))
    have heq : e.2.1 = n+1 := by omega
    rcases grid_edge_kind (hA h) with hr|hr
    · have hcol := congrArg (fun z : Edge => z.2.1) hr
      change e.2.1 = e.1.1 at hcol
      rw [← hcol,heq] at hr
      exact Or.inl ⟨hr ▸ h,hr⟩
    · have hcol := congrArg (fun z : Edge => z.2.1) hr
      change e.2.1 = e.1.1+1 at hcol
      have hcol' : e.1.1 = n := by omega
      rw [hcol'] at hr
      cases hrow : e.1.2
      · rw [hrow] at hr
        exact Or.inr (Or.inr (Or.inl ⟨hr ▸ h,hr⟩))
      · rw [hrow] at hr
        exact Or.inr (Or.inl ⟨hr ▸ h,hr⟩)

#print axioms prefix_append_choice

end LadderMark
