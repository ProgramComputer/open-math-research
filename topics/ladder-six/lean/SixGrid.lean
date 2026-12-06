import SixGraph

namespace Six
open scoped BigOperators

theorem sum_insert_edge (B : Piece) (e : Edge) (he : e ∉ B)
    (f : Piece → Polynomial ℝ) :
    ∑ A ∈ (insert e B : Piece).powerset, f A =
      ∑ A ∈ B.powerset, (f A + f (insert e A)) := by
  have absent {A : Piece} (hA : A ∈ B.powerset) : e ∉ A :=
    Finset.notMem_of_mem_powerset_of_notMem hA he
  have disjoint : Disjoint B.powerset (B.powerset.image (insert e)) := by
    apply Finset.disjoint_left.mpr
    intro A hA hi
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hi
    exact absent hA (Finset.mem_insert_self _ _)
  rw [Finset.powerset_insert, Finset.sum_union disjoint, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_image
  intro A hA C hC h
  simpa [Finset.erase_insert (absent hA), Finset.erase_insert (absent hC)] using
    congrArg (fun S : Piece => S.erase e) h

theorem grid_endpoints_lt {n : ℕ} {e : Edge} (h : e ∈ grid n) :
    e.1.1 < n ∧ e.2.1 < n := by
  induction n with
  | zero => simp [grid] at h
  | succ n ih =>
    cases n with
    | zero =>
      simp only [grid, Finset.mem_singleton] at h
      subst e
      simp [rung]
    | succ n =>
      simp only [grid, Finset.mem_insert] at h
      rcases h with rfl | rfl | rfl | h
      · simp [rung]
      · exact ⟨by simp [rail]; omega, Nat.lt_succ_self _⟩
      · exact ⟨by simp [rail]; omega, Nat.lt_succ_self _⟩
      · exact ⟨Nat.lt_succ_of_lt (ih h).1, Nat.lt_succ_of_lt (ih h).2⟩

theorem grid_site_fresh {n : ℕ} {v : Site} (h : n ≤ v.1) :
    ¬ usesSite (grid n) v := by
  rintro ⟨e, he, hv⟩
  obtain ⟨h₁, h₂⟩ := grid_endpoints_lt he
  rcases hv with hv | hv
  · exact (Nat.not_lt_of_ge h) (hv ▸ h₁)
  · exact (Nat.not_lt_of_ge h) (hv ▸ h₂)

theorem top_fresh (n : ℕ) : ¬ usesSite (grid (n+1)) (n+1,false) :=
  grid_site_fresh (Nat.le_refl _)

theorem bottom_fresh (n : ℕ) :
    ¬ usesSite (insert (rail n false) (grid (n+1))) (n+1,true) := by
  rintro ⟨e, he, hv⟩
  rcases Finset.mem_insert.mp he with rfl | he
  · simp [touches, rail] at hv
  · exact grid_site_fresh (Nat.le_refl (n+1)) ⟨e, he, hv⟩

theorem top_edge_fresh (n : ℕ) : rail n false ∉ grid (n+1) :=
  fun h => top_fresh n ⟨rail n false, h, Or.inr rfl⟩

theorem bottom_edge_fresh (n : ℕ) :
    rail n true ∉ (insert (rail n false) (grid (n+1)) : Piece) :=
  fun h => bottom_fresh n ⟨rail n true, h, Or.inr rfl⟩

theorem rung_fresh (n : ℕ) :
    rung (n+1) ∉ (insert (rail n true) (insert (rail n false) (grid (n+1))) : Piece) := by
  simp only [Finset.mem_insert, not_or]
  refine ⟨?_, ?_, ?_⟩
  · simp [rung, rail]
  · simp [rung, rail]
  · intro h
    exact (Nat.lt_irrefl _) (grid_endpoints_lt h).1

end Six
