import MarkedObserve

namespace LadderMark

open Six

theorem good_observe (A : Piece) (x y : Site) : Free.good (observe A x y) := by
  unfold observe
  split
  · rename_i h
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h.2)
  · trivial

private theorem part_uses_iff {A : Piece} {x : Site} :
    part A x ≠ ∅ ↔ usesSite A x := by
  constructor
  · intro h
    obtain ⟨e,he,ht⟩ := part_uses h
    exact ⟨e,part_subset A x he,ht⟩
  · rintro ⟨e,he,hv⟩ heq
    rw [← edges_blocks A] at he
    obtain ⟨a,ha,hea⟩ := mem_edges.mp he
    have hpart := part_eq ha (show usesSite a x from ⟨e,hea,hv⟩)
    rw [heq] at hpart
    exact empty_not_mem A (hpart.symm ▸ ha)

theorem observe_active_iff (A : Piece) (x y : Site) (r : Bool) :
    whiteAt (observe A x y) r = true ↔ usesSite A (if r then y else x) := by
  unfold observe
  split
  · rename_i h
    have hx := (part_uses_iff (A := A) (x := x)).mp h.2
    have hy := (part_uses_iff (A := A) (x := y)).mp (h.1 ▸ h.2)
    cases r <;> simp [whiteAt,hx,hy]
  · cases r <;> simp [whiteAt,part_uses_iff]

theorem pack_marked (m : Mask) (w r : State) (i : Bool) :
    (pack m w r).marked i = m.has i := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> cases i <;>
    cases ht : tiedState w <;> cases hr : tiedState r <;>
    cases hf : whiteAt w false <;> cases hh : whiteAt w true <;>
    simp [pack, Boundary.marked, Mask.has, ht,hr,hf,hh]

theorem pack_white {m : Mask} {w r : State}
    (h : ∀ i, m.has i = true → whiteAt w i = false) :
    (pack m w r).whiteState = normalize w := by
  have hf := h false
  have ht := h true
  rcases m with ⟨a,b⟩
  cases w with
  | joint n =>
    cases a <;> cases b <;> simp [Mask.has, whiteAt] at hf ht
    rfl
  | split x y =>
    cases a <;> cases b <;> cases x <;> cases y <;>
      simp [Mask.has, whiteAt] at hf ht
    all_goals cases r <;>
      simp [pack, tiedState, whiteAt, normalize, Boundary.whiteState]

theorem pack_red {m : Mask} {w r : State}
    (h : ∀ i, whiteAt r i = true → m.has i = true) :
    tiedState (pack m w r).redState = tiedState r := by
  rcases m with ⟨a,b⟩
  have hf := h false
  have ht := h true
  cases r with
  | joint n =>
    cases a <;> cases b <;> simp [Mask.has, whiteAt] at hf ht
    rfl
  | split x y =>
    cases a <;> cases b <;>
      cases hw : tiedState w <;> cases hfw : whiteAt w false <;> cases htw : whiteAt w true <;>
      simp only [pack,hw,hfw,htw,Bool.false_eq_true,ite_false,ite_true] <;>
      rfl

theorem normalized_advance_eq (c : Choice) (x y : State)
    (hx : Free.good x) (hy : Free.good y) (he : normalize x = normalize y) :
    normalize (c.advance x).1 = normalize (c.advance y).1 ∧
      (c.advance x).2 = (c.advance y).2 := by
  have hf (u : State) (h : Free.good u) : Free.good u.flip := by
    cases u <;> exact h
  have h₁x := normalize_slide x hx c.1
  have h₁y := normalize_slide y hy c.1
  have h₁ := h₁x.1.trans (he ▸ h₁y.1.symm)
  have hw₁ := h₁x.2.1.trans (he ▸ h₁y.2.1.symm)
  have h₂x := normalize_slide _ (hf _ h₁x.2.2) c.2.1
  have h₂y := normalize_slide _ (hf _ h₁y.2.2) c.2.1
  simp only [normalize_flip] at h₂x h₂y
  have h₂ := h₂x.1.trans (h₁ ▸ h₂y.1.symm)
  have hw₂ := h₂x.2.1.trans (h₁ ▸ h₂y.2.1.symm)
  simp only [Choice.advance]
  rw [hw₁,hw₂]
  constructor
  · split
    · rw [normalize_link, normalize_link (u := (((y.slide c.1).1.flip.slide c.2.1).1.flip)),
        normalize_flip, normalize_flip, h₂]
    · rw [normalize_flip, normalize_flip, h₂]
  · rfl

/-- The two-color observation made from original graph components, with
an isolated marked site represented by membership in the mark mask. -/
noncomputable def observeColors (w r : Piece) (m : Mask) (n : ℕ) : Boundary :=
  pack m (observe w (n,false) (n,true)) (observe r (n,false) (n,true))

/-- Observing the enlarged graph gives the prediction of the oriented
local step, including the power of the weight for closed unmarked components. -/
theorem colored_append_observe {A B : Piece} {n : ℕ} {m m' : Mask}
    {c : Choice} {d : Boundary} {w : Weight}
    (hA : A ⊆ grid (n+1)) (hB : B ⊆ grid (n+1))
    (white : ∀ r, m.has r = true → ¬ usesSite A (n,r))
    (red : ∀ r, usesSite B (n,r) → m.has r = true)
    (h : step (observeColors A B m n) m' c = some (d,w)) :
    let b := observeColors A B m n
    let A' := (c.restrict b m' false).append n A
    let B' := (c.restrict b m' true).append n B
    observeColors A' B' m' (n+1) = d ∧
      (rest A' (n+1,false) (n+1,true)).card = (rest A (n,false) (n,true)).card + w.2 := by
  let b := observeColors A B m n
  let uw := observe A (n,false) (n,true)
  let ur := observe B (n,false) (n,true)
  let wc := c.restrict b m' false
  let rc := c.restrict b m' true
  have hc := step_tracks_colors b m' c
  rw [show step b m' c = some (d,w) from h] at hc
  have hpred : d = pack m' (wc.advance b.whiteState).1 (rc.advance b.redState).1 ∧
     w.2 = (wc.advance b.whiteState).2 := of_decide_eq_true hc
  have hw : b.whiteState = normalize uw := by
    apply pack_white
    intro i hm
    cases hwi : whiteAt uw i
    · rfl
    · have hs := (observe_active_iff A (n,false) (n,true) i).mp hwi
      have hs' : usesSite A (n,i) := by cases i <;> exact hs
      exact False.elim (white i hm hs')
  have hr : tiedState b.redState = tiedState ur := by
    apply pack_red
    intro i hi
    have hs := (observe_active_iff B (n,false) (n,true) i).mp hi
    apply red
    cases i <;> exact hs
  have hg (b : Boundary) : Free.good b.whiteState := by
    cases b
    all_goals first | cases ‹Bool› <;> simp [Boundary.whiteState, Free.good] |
      simp [Boundary.whiteState, Free.good]
  have ho := normalized_advance_eq wc uw b.whiteState
    (good_observe _ _ _) (hg b) (by rw [hw]; exact (by
      cases uw with
      | joint => rfl
      | split i j => cases i <;> cases j <;> rfl))
  have hred := tied_advance_eq rc ur b.redState hr.symm
  have hA' := append_observe hA wc
  have hB' := append_observe hB rc
  change
    pack m' (observe (wc.append n A) (n+1,false) (n+1,true))
      (observe (rc.append n B) (n+1,false) (n+1,true)) = d ∧
    (rest (wc.append n A) (n+1,false) (n+1,true)).card =
      (rest A (n,false) (n,true)).card + w.2
  rw [hA'.1,hB'.1,hA'.2,hpred.1,hpred.2]
  exact ⟨pack_invariant ho.1 hred, congrArg (_ + ·) ho.2⟩

#print axioms colored_append_observe

end LadderMark
