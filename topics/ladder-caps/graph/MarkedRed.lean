import MarkedValidity

namespace LadderMark

open Six

/-- The normalized states that an ordinary visit of one color can attain. -/
inductive Normalized
  | empty | top | bottom | separate | joined
  deriving DecidableEq, Repr

def Normalized.state : Normalized → State
  | .empty => .split 0 0
  | .top => .split 1 0
  | .bottom => .split 0 1
  | .separate => .split 1 1
  | .joined => .joint 1

theorem normalize_exists (u : State) : ∃ x : Normalized, normalize u = x.state := by
  cases u with
  | joint => exact ⟨.joined,rfl⟩
  | split a b =>
    cases a <;> cases b
    · exact ⟨.empty,rfl⟩
    · exact ⟨.bottom,rfl⟩
    · exact ⟨.top,rfl⟩
    · exact ⟨.separate,rfl⟩

def redCompatible (b : Boundary) (u : State) : Prop :=
  tiedState u = tiedState b.redState ∧
  (whiteAt u false = true → b.marked false = true) ∧
  (whiteAt u true = true → b.marked true = true)

instance (b : Boundary) (u : State) : Decidable (redCompatible b u) := by
  unfold redCompatible
  infer_instance

theorem redCompatible_normalize {b : Boundary} {u : State} :
    redCompatible b (normalize u) ↔ redCompatible b u := by
  simp only [redCompatible, tiedState_normalize, whiteAt_normalize]

theorem redCompatible_observeColors {A B : Piece} {m : Mask} {n : ℕ}
    (h : ∀ i, usesSite B (n,i) → m.has i = true) :
    redCompatible (observeColors A B m n) (observe B (n,false) (n,true)) := by
  let u := observe B (n,false) (n,true)
  have hs (i : Bool) (hi : whiteAt u i = true) : m.has i = true := by
    apply h
    have hv := (observe_active_iff B (n,false) (n,true) i).mp hi
    cases i <;> exact hv
  refine ⟨(pack_red hs).symm, ?_, ?_⟩
  · rw [observeColors, pack_marked]
    exact hs false
  · rw [observeColors, pack_marked]
    exact hs true

def keepsRails (b : Boundary) (top bottom : Bool) : Bool :=
  if b.marked false && b.marked true && b.joined' then top || bottom
  else (!b.marked false || top) && (!b.marked true || bottom)

set_option maxRecDepth 4096 in
theorem red_no_closure_check (b : Boundary) (r : Normalized) (x y : Bool) :
    redCompatible b r.state → keepsRails b x y = true →
      (Choice.advance (x && b.marked false, y && b.marked true, false) r.state).2 = 0 := by
  cases b <;> cases r <;> cases x <;> cases y
  all_goals first | cases ‹Bool› <;> decide | decide

theorem Choice.advance_closeDependsOnRails (c : Choice) (u : State) :
    (c.advance u).2 = (Choice.advance (c.1,c.2.1,false) u).2 := rfl

theorem red_no_closure {b : Boundary} {u : State} {m : Mask} {c : Choice}
    (hr : redCompatible b u) (hgood : Free.good u)
    (hm : m ≠ (false,false)) (hstep : (step b m c).isSome = true) :
    ((c.restrict b m true).advance u).2 = 0 := by
  obtain ⟨r,hr'⟩ := normalize_exists u
  have hrN := redCompatible_normalize.mpr hr
  rw [hr'] at hrN
  have hk := (step_success_iff b m c).mp hstep
  have hk' : keepsRails b c.1 c.2.1 = true := by
    simpa [persists, keepsRails, beq_iff_eq, hm] using hk.2
  have hg : Free.good r.state := by cases r <;> simp [Normalized.state,Free.good]
  have hcasts : normalize r.state = r.state := by cases r <;> rfl
  have htrans := (normalized_advance_eq (c.restrict b m true) u r.state hgood hg
    (hr'.trans hcasts.symm)).2
  rw [htrans,Choice.advance_closeDependsOnRails]
  simpa [Choice.restrict] using red_no_closure_check b r c.1 c.2.1 hrN hk'

theorem normalized_finish (u : State) : (normalize u).finish = u.finish := by
  cases u with
  | joint => rfl
  | split a b => cases a <;> cases b <;> rfl

set_option maxRecDepth 4096 in
theorem red_finish_check (b : Boundary) (u : Normalized) :
    redCompatible b u.state → b ≠ .markedSeparate → u.state.finish ≤ 1 := by
  cases b <;> cases u
  all_goals first | cases ‹Bool› <;> decide | decide

/-- At a permitted exit, at most one red edge-containing component can
meet the boundary. This complements the no-closure invariant on marked
steps. -/
theorem red_finish_le_one {b : Boundary} {u : State}
    (h : redCompatible b u) (hEnd : b ≠ .markedSeparate) :
    u.finish ≤ 1 := by
  obtain ⟨r,hr⟩ := normalize_exists u
  rw [← normalized_finish,hr]
  exact red_finish_check b r (hr ▸ redCompatible_normalize.mpr h) hEnd

theorem red_rest_invariant {A B : Piece} {n : ℕ} {m m' : Mask} {c : Choice}
    (hB : B ⊆ grid (n+1)) (hr : ∀ i, usesSite B (n,i) → m.has i = true)
    (hm : m' ≠ (false,false))
    (h : (step (observeColors A B m n) m' c).isSome = true) :
    let b := observeColors A B m n
    let B' := (c.restrict b m' true).append n B
    (rest B' (n+1,false) (n+1,true)).card =
      (rest B (n,false) (n,true)).card := by
  have hn := red_no_closure (redCompatible_observeColors hr) (good_observe _ _ _) hm h
  have H := (append_observe hB (c.restrict (observeColors A B m n) m' true)).2
  simpa only [hn,Nat.add_zero] using H

/-- A red prefix with no closed blocks becomes one connected nonempty
edge set when it can leave the marked phase and has at least one edge. -/
theorem red_connected_of_end {A B : Piece} {n : ℕ} {m : Mask}
    (hr : ∀ i, usesSite B (n,i) → m.has i = true)
    (hRest : (rest B (n,false) (n,true)).card = 0)
    (hEnd : observeColors A B m n ≠ .markedSeparate) (hB : B.Nonempty) :
    Connected B := by
  have H := finish_count B (n,false) (n,true)
  rw [hRest, Nat.zero_add] at H
  have hle := red_finish_le_one (redCompatible_observeColors hr) hEnd
  have hpos : 0 < (blocks B).card := by
    apply Finset.card_pos.mpr
    obtain ⟨e,he⟩ := hB
    rw [← edges_blocks B] at he
    obtain ⟨q,hq,_⟩ := mem_edges.mp he
    exact ⟨q,hq⟩
  exact connected_of_blocks_card_one (by omega)

#print axioms red_rest_invariant
#print axioms red_connected_of_end

end LadderMark

namespace LadderMark

open Six

theorem ghost_forces_rail_check (b : Boundary) (r : Normalized) (x y i : Bool) :
    redCompatible b r.state → b.marked i = true → whiteAt r.state i = false →
      keepsRails b x y = true → (if i then y else x) = true := by
  cases b <;> cases r <;> cases x <;> cases y <;> cases i
  all_goals first | cases ‹Bool› <;> decide | decide

/-- An isolated marked site of a continuing trace has to acquire a red
rail at the next step. -/
theorem ghost_forces_rail {b : Boundary} {u : State} {m : Mask} {c : Choice} {i : Bool}
    (hr : redCompatible b u) (hm : m ≠ (false,false))
    (hstep : (step b m c).isSome = true) (hav : b.marked i = true)
    (hghost : whiteAt u i = false) : (if i then c.2.1 else c.1) = true := by
  obtain ⟨r,he⟩ := normalize_exists u
  have hN := redCompatible_normalize.mpr hr
  have hW : whiteAt (normalize u) i = false := by rwa [whiteAt_normalize]
  rw [he] at hN hW
  have hkeep := (step_success_iff b m c).mp hstep
  have hk' : keepsRails b c.1 c.2.1 = true := by
    simpa [persists, keepsRails, beq_iff_eq, hm] using hkeep.2
  exact ghost_forces_rail_check b r c.1 c.2.1 i hN hav hW hk'

theorem ghost_at_end_check (b : Boundary) (r : Normalized) (i : Bool) :
    redCompatible b r.state → b.marked i = true → whiteAt r.state i = false →
      b ≠ .markedSeparate → r.state.finish = 0 := by
  cases b <;> cases r <;> cases i
  all_goals first | cases ‹Bool› <;> decide | decide

/-- An isolated marked site at an allowed exit leaves no red blocks. If
no red blocks closed earlier, the entire trace has marked degree zero. -/
theorem ghost_at_end {b : Boundary} {u : State} {i : Bool}
    (hr : redCompatible b u) (hav : b.marked i = true)
    (hghost : whiteAt u i = false) (hEnd : b ≠ .markedSeparate) :
    u.finish = 0 := by
  obtain ⟨r,he⟩ := normalize_exists u
  have hN := redCompatible_normalize.mpr hr
  have hW : whiteAt (normalize u) i = false := by rwa [whiteAt_normalize]
  rw [he] at hN hW
  rw [← normalized_finish,he]
  exact ghost_at_end_check b r i hN hav hW hEnd

#print axioms ghost_forces_rail
#print axioms ghost_at_end

end LadderMark
