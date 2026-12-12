import MarkedAdvance

namespace LadderMark
open Six

theorem insertIf_card {A : Piece} {e : Edge} (he : e ∉ A) (b : Bool) :
    (insertIf e A b).card = A.card + b.toNat := by
  cases b
  · rfl
  · exact Finset.card_insert_of_notMem he

theorem append_card {A : Piece} {n : ℕ} (hA : A ⊆ grid (n+1)) (c : Choice) :
    (c.append n A).card = A.card + c.edges.length := by
  let A₁ := insertIf (rail n false) A c.1
  let A₂ := insertIf (rail n true) A₁ c.2.1
  have hs₁ : A₁ ⊆ insert (rail n false) (grid (n+1)) := insertIf_subset_insert hA _ _
  have hs₂ : A₂ ⊆ insert (rail n true) (insert (rail n false) (grid (n+1))) :=
    insertIf_subset_insert hs₁ _ _
  have h₁ := insertIf_card (fun h => top_edge_fresh n (hA h)) c.1
  have h₂ := insertIf_card (fun h => bottom_edge_fresh n (hs₁ h)) c.2.1
  have h₃ := insertIf_card (fun h => rung_fresh n (hs₂ h)) c.2.2
  change A₁.card = _ at h₁
  change A₂.card = A₁.card + _ at h₂
  change (c.append n A).card = A₂.card + _ at h₃
  rw [h₃,h₂,h₁]
  rcases c with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> simp [Choice.edges,Bool.toNat,Nat.add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem step_weight_red_edges_checked (b : Boundary) (m : Mask) (c : Choice) :
    (match step b m c with
      | none => true
      | some (_,w) => decide (w.1 = (c.restrict b m true).edges.length)) = true := by
  rcases m with ⟨a,b'⟩
  rcases c with ⟨x,y,z⟩
  cases b <;> cases a <;> cases b' <;> cases x <;> cases y <;> cases z
  all_goals first | cases ‹Bool› <;> decide | decide

/-- The powers of the marked-edge variable count precisely the newly
selected red edges. -/
theorem step_weight_red_edges {b : Boundary} {m : Mask} {c : Choice}
    {d : Boundary} {w : Weight} (h : step b m c = some (d,w)) :
    w.1 = (c.restrict b m true).edges.length := by
  have he := step_weight_red_edges_checked b m c
  rw [h] at he
  exact of_decide_eq_true he

theorem terminal_weight_checked (b : Boundary) :
    (match terminal b with
    | [w] => decide (w.1 = 0 ∧ w.2 = b.whiteState.finish)
    | [] => b == .markedSeparate
    | _ => false) = true := by
  cases b
  all_goals first | cases ‹Bool› <;> decide | decide

theorem terminal_weight {b : Boundary} {w : Weight} (h : terminal b = [w]) :
    w.1 = 0 ∧ w.2 = b.whiteState.finish := by
  have hh := terminal_weight_checked b
  rw [h] at hh
  exact of_decide_eq_true hh

theorem normalize_finish (u : State) : (normalize u).finish = u.finish := by
  cases u with
  | joint => rfl
  | split a b => cases a <;> cases b <;> rfl

/-- The terminal step closes precisely the remaining unmarked components
that meet the last frontier. -/
theorem terminal_white_blocks {A B : Piece} {n : ℕ} {m : Mask} {w : Weight}
    (h : ∀ i, m.has i = true → ¬ usesSite A (n,i))
    (ht : terminal (observeColors A B m n) = [w]) :
    (blocks A).card = (rest A (n,false) (n,true)).card + w.2 := by
  have hw := (terminal_weight ht).2
  rw [observeColors, pack_white] at hw
  · rw [hw,normalize_finish]
    exact finish_count _ _ _
  · intro i hi
    by_cases hh : whiteAt (observe A (n,false) (n,true)) i = true
    · have hv := (observe_active_iff A (n,false) (n,true) i).mp hh
      exact False.elim (h i hi (by cases i <;> exact hv))
    · revert hh
      generalize whiteAt (observe A (n,false) (n,true)) i = b
      cases b <;> decide

#print axioms append_card
#print axioms terminal_white_blocks

end LadderMark
