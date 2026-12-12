import MarkedColors
import MarkedLocal

namespace LadderMark

open Six

def insertIf (e : Edge) (A : Piece) (take : Bool) : Piece :=
  if take then insert e A else A

def Choice.append (c : Choice) (n : ℕ) (A : Piece) : Piece :=
  insertIf (rung (n+1))
    (insertIf (rail n true) (insertIf (rail n false) A c.1) c.2.1) c.2.2

/-- One column of the original edge-set transfer, with no cap and no
compression of the two boundary component sizes. -/
def Choice.advance (c : Choice) (u : State) : State × ℕ :=
  let a := u.slide c.1
  let b := a.1.flip.slide c.2.1
  (if c.2.2 then b.1.flip.link else b.1.flip, a.2 + b.2)

theorem insertIf_subset_insert {A B : Piece} (h : A ⊆ B) (e : Edge) (take : Bool) :
    insertIf e A take ⊆ insert e B := by
  cases take
  · exact h.trans (Finset.subset_insert _ _)
  · exact Finset.insert_subset_insert e h

theorem append_subset_grid {A : Piece} {n : ℕ} (hA : A ⊆ grid (n+1)) (c : Choice) :
    c.append n A ⊆ grid (n+2) :=
  insertIf_subset_insert (insertIf_subset_insert (insertIf_subset_insert hA _ _) _ _) _ _

theorem not_usesSite_of_subset {A B : Piece} {v : Site} (h : A ⊆ B) (hv : ¬ usesSite B v) :
    ¬ usesSite A v := by
  rintro ⟨e,he,ht⟩
  exact hv ⟨e,h he,ht⟩

private theorem observe_move {A : Piece} {x y z : Site}
    (hyx : y ≠ x) (hyz : y ≠ z) (hz : ¬ usesSite A z) (take : Bool) :
    observe (insertIf (x,z) A take) z y = ((observe A x y).slide take).1 ∧
    (rest (insertIf (x,z) A take) z y).card =
      (rest A x y).card + ((observe A x y).slide take).2 := by
  cases take
  · exact forget hz x y
  · refine ⟨rail_state hyx hyz hz, ?_⟩
    have h : ((observe A x y).slide true).2 = 0 := by
      cases observe A x y <;> rfl
    rw [h, Nat.add_zero]
    exact rail_rest hyx hyz hz

private theorem observe_rung {A : Piece} {x y : Site} (hf : (x,y) ∉ A) (take : Bool) :
    observe (insertIf (x,y) A take) x y =
      (if take then (observe A x y).link else observe A x y) ∧
    rest (insertIf (x,y) A take) x y = rest A x y := by
  cases take
  · exact ⟨rfl,rfl⟩
  · exact ⟨(growth_link hf 0).1,(growth_link hf 0).2.1⟩

/-- The original graph observation and weight of newly closed components
agree with the uncompressed one-column move. -/
theorem append_observe {A : Piece} {n : ℕ} (hA : A ⊆ grid (n+1)) (c : Choice) :
    let u := observe A (n,false) (n,true)
    let A' := c.append n A
    observe A' (n+1,false) (n+1,true) = (c.advance u).1 ∧
      (rest A' (n+1,false) (n+1,true)).card =
        (rest A (n,false) (n,true)).card + (c.advance u).2 := by
  let A₁ := insertIf (rail n false) A c.1
  let A₂ := insertIf (rail n true) A₁ c.2.1
  have h₁sub : A₁ ⊆ insert (rail n false) (grid (n+1)) :=
    insertIf_subset_insert hA _ _
  have h₂sub : A₂ ⊆ insert (rail n true) (insert (rail n false) (grid (n+1))) :=
    insertIf_subset_insert h₁sub _ _
  have hf₁ := not_usesSite_of_subset hA (top_fresh n)
  have hf₂ := not_usesSite_of_subset h₁sub (bottom_fresh n)
  have hfr : rung (n+1) ∉ A₂ := fun h => rung_fresh n (h₂sub h)
  have h₁ := observe_move (show (n,true) ≠ (n,false) from by simp)
    (show (n,true) ≠ (n+1,false) from by simp) hf₁ c.1
  have h₂ := observe_move (show (n+1,false) ≠ (n,true) from by simp)
    (show (n+1,false) ≠ (n+1,true) from by simp) hf₂ c.2.1
  have hr := observe_rung hfr c.2.2
  change observe (insertIf (rung (n+1)) A₂ c.2.2) (n+1,false) (n+1,true) = _ ∧
    rest (insertIf (rung (n+1)) A₂ c.2.2) (n+1,false) (n+1,true) = _ at hr
  change observe A₁ (n+1,false) (n,true) = _ ∧ (rest A₁ _ _).card = _ at h₁
  change observe A₂ (n+1,true) (n+1,false) = _ ∧ (rest A₂ _ _).card = _ at h₂
  change observe (insertIf (rung (n+1)) A₂ c.2.2) (n+1,false) (n+1,true) =
    (c.advance (observe A (n,false) (n,true))).1 ∧
    (rest (insertIf (rung (n+1)) A₂ c.2.2) (n+1,false) (n+1,true)).card =
      (rest A (n,false) (n,true)).card + (c.advance (observe A (n,false) (n,true))).2
  simp only [Choice.advance]
  rw [hr.1,hr.2]
  rw [observe_flip A₂ (n+1,true) (n+1,false), rest_comm A₂ (n+1,false) (n+1,true),
    h₂.1, h₂.2]
  rw [observe_flip A₁ (n+1,false) (n,true),rest_comm A₁ (n,true) (n+1,false),
    h₁.1,h₁.2]
  simp only [Nat.add_assoc, and_self]

/-- Old age of an active component is irrelevant to the transfer. -/
def normalize : State → State
  | .split a b => .split (if a = 0 then 0 else 1) (if b = 0 then 0 else 1)
  | .joint _ => .joint 1

def tiedState : State → Bool
  | .split _ _ => false
  | .joint _ => true

def whiteAt (u : State) (r : Bool) : Bool :=
  match u with
  | .split a b => decide ((if r then b else a) ≠ 0)
  | .joint _ => true

def Boundary.whiteState : Boundary → State
  | .single false | .markedActive true => .split 1 0
  | .single true | .markedActive false => .split 0 1
  | .separate => .split 1 1
  | .joined => .joint 1
  | _ => .split 0 0

def Boundary.redState : Boundary → State
  | .markedJoined => .joint 1
  | _ => .split 0 0

def pack (m : Mask) (w r : State) : Boundary :=
  match m with
  | (true,true) => if tiedState r then .markedJoined else .markedSeparate
  | (true,false) => if whiteAt w true then .markedActive false else .markedIdle false
  | (false,true) => if whiteAt w false then .markedActive true else .markedIdle true
  | (false,false) =>
      if tiedState w then .joined
      else if whiteAt w false then
        if whiteAt w true then .separate else .single false
      else if whiteAt w true then .single true else .empty

def Choice.restrict (c : Choice) (b : Boundary) (m : Mask) (red : Bool) : Choice :=
  (c.1 && (b.marked false == red),
   c.2.1 && (b.marked true == red),
   c.2.2 && (m.has false == red))

theorem normalize_flip (u : State) : normalize u.flip = (normalize u).flip := by
  cases u <;> rfl

theorem normalize_link (u : State) : normalize u.link = normalize (normalize u).link := by
  cases u <;> rfl

theorem normalize_slide (u : State) (h : Free.good u) (d : Bool) :
    normalize (u.slide d).1 = normalize ((normalize u).slide d).1 ∧
      (u.slide d).2 = ((normalize u).slide d).2 ∧ Free.good (u.slide d).1 := by
  cases u with
  | split a b =>
    cases a <;> cases b <;> cases d <;> simp [State.slide, normalize, Free.good]
  | joint k =>
    cases k with
    | zero => simp [Free.good] at h
    | succ k => cases d <;> simp [State.slide, normalize, Free.good]

theorem tied_advance_eq (c : Choice) (x y : State)
    (h : tiedState x = tiedState y) :
    tiedState (c.advance x).1 = tiedState (c.advance y).1 := by
  rcases c with ⟨ra,rb,rg⟩
  cases x <;> cases y <;> cases ra <;> cases rb <;> cases rg <;>
    simp [tiedState, Choice.advance, State.slide, State.flip, State.link] at *

theorem tiedState_normalize (u : State) : tiedState (normalize u) = tiedState u := by
  cases u <;> rfl

theorem whiteAt_normalize (u : State) (r : Bool) :
    whiteAt (normalize u) r = whiteAt u r := by
  cases u with
  | joint n => rfl
  | split a b => cases a <;> cases b <;> cases r <;> rfl

theorem pack_invariant {m : Mask} {w w' r r' : State}
    (hw : normalize w = normalize w') (hr : tiedState r = tiedState r') :
    pack m w r = pack m w' r' := by
  have h₁ : tiedState w = tiedState w' := by
    rw [← tiedState_normalize w, ← tiedState_normalize w', hw]
  have h₂ (i : Bool) : whiteAt w i = whiteAt w' i := by
    rw [← whiteAt_normalize w, ← whiteAt_normalize w', hw]
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> simp [pack, h₁,h₂,hr]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Check the two-color interpretation of the local prediction in terms
of the usual one-color frontier moves. The test also verifies both choices
of orientation in each oriented boundary state. -/
theorem step_tracks_colors (b : Boundary) (m : Mask) (c : Choice) :
    (match step b m c with
    | none => true
    | some (d,w) =>
        let blue := (c.restrict b m false).advance b.whiteState
        let red := (c.restrict b m true).advance b.redState
        decide (d = pack m blue.1 red.1 ∧ w.2 = blue.2)) = true := by
  rcases m with ⟨ma,mb⟩
  rcases c with ⟨ca,cb,cc⟩
  cases b <;> cases ma <;> cases mb <;> cases ca <;> cases cb <;> cases cc
  all_goals first | cases ‹Bool› <;> decide | decide

#print axioms append_observe
#print axioms step_tracks_colors

end LadderMark
