import MarkedValidity
import MarkedWeights

namespace LadderMark

open Six

def firstGraph (m : Mask) (r mark : Bool) : Piece :=
  insertIf (rung 0) ∅ (r && (m.has false == mark))

private theorem observe_initial (q : Bool) :
    observe (insertIf (rung 0) ∅ q) (0,false) (0,true) =
      (if q then State.joint 1 else State.split 0 0) := by
  classical
  have h (x : Site) : part ∅ x = ∅ := part_empty (by simp [usesSite])
  have he : observe ∅ (0,false) (0,true) = .split 0 0 := by
    simp [observe,tied,h]
  cases q
  · exact he
  · have hh := (growth_link (A := ∅) (x := (0,false)) (y := (0,true)) (by simp) 0).1
    rw [he] at hh
    exact hh

/-- Before any rail is available, the single rung and two mark bits
produce precisely the initial graph observation. -/
theorem firstGraph_observe {m : Mask} {r : Bool} {d : Boundary} {w : Weight}
    (h : step .empty m (false,false,r) = some (d,w)) :
    observeColors (firstGraph m r false) (firstGraph m r true) m 0 = d ∧
    w.2 = 0 := by
  have htrack := step_tracks_colors .empty m (false,false,r)
  rw [h] at htrack
  have ht : d = pack m
      ((Choice.restrict (false,false,r) .empty m false).advance Boundary.empty.whiteState).1
      ((Choice.restrict (false,false,r) .empty m true).advance Boundary.empty.redState).1 ∧
      w.2 = ((Choice.restrict (false,false,r) .empty m false).advance Boundary.empty.whiteState).2 :=
    of_decide_eq_true htrack
  unfold observeColors firstGraph
  rw [observe_initial, observe_initial, ht.1, ht.2]
  exact ⟨rfl, rfl⟩

theorem terminal_nonempty_of_ne_separate (b : Boundary) (h : b ≠ .markedSeparate) :
    ∃ w : Weight, terminal b = [w] := by
  cases b
  all_goals first | contradiction | cases ‹Bool› <;> exact ⟨_,rfl⟩ | exact ⟨_,rfl⟩

theorem terminal_separate_eq_empty (b : Boundary) (h : b = .markedSeparate) :
    terminal b = [] := by subst b; rfl

theorem observeColors_ne_separate {R W : Piece} {n : ℕ} (hc : Connected R) :
    observeColors W R (maskAt R n) n ≠ .markedSeparate := by
  intro e
  have hm (i : Bool) : (maskAt R n).has i = true := by
    rw [← pack_marked (maskAt R n) (observe W (n,false) (n,true)) (observe R (n,false) (n,true))]
    change (observeColors W R (maskAt R n) n).marked i = true
    rw [e]
    rfl
  have he : maskAt R n = (true,true) := Prod.ext (hm false) (hm true)
  have ht : tiedState (observe R (n,false) (n,true)) = true :=
    tiedState_observe_iff.mpr (tied_of_connected hc (maskAt_has.mp (hm false)) (maskAt_has.mp (hm true)))
  unfold observeColors at e
  simp [he, pack, ht] at e

theorem prefix_of_full_grid {A : Piece} {n : ℕ} (hA : A ⊆ grid (n+1)) :
    prefixEdges A n = A := by
  apply Finset.Subset.antisymm (prefixEdges_subset A n)
  intro e he
  obtain ⟨h₁,h₂⟩ := grid_endpoints_lt (hA he)
  exact mem_prefixEdges.mpr ⟨he,Nat.le_of_lt_succ h₁,Nat.le_of_lt_succ h₂⟩

/-- A connected marked graph can finish, and the terminal exponent
accounts for all unclosed white blocks. -/
theorem terminal_literal {R W : Piece} {n : ℕ} (hc : Connected R) (hd : ¬ meets R W) :
    ∃ w : Weight, terminal (observeColors W R (maskAt R n) n) = [w] ∧
      (blocks W).card = (rest W (n,false) (n,true)).card + w.2 := by
  obtain ⟨w,hw⟩ := terminal_nonempty_of_ne_separate _ (observeColors_ne_separate hc)
  refine ⟨w,hw,terminal_white_blocks ?_ hw⟩
  intro i hR hW
  exact hd ⟨(n,i),maskAt_has.mp hR,hW⟩

#print axioms firstGraph_observe
#print axioms terminal_literal

end LadderMark
