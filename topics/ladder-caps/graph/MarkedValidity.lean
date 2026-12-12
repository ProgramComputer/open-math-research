import MarkedGeometry

namespace LadderMark

open Six

def persists (b : Boundary) (m : Mask) (c : Choice) : Bool :=
  if m == (false,false) then !(b.marked false && b.marked true) || b.joined'
  else if b.marked false && b.marked true && b.joined' then c.1 || c.2.1
  else (!b.marked false || c.1) && (!b.marked true || c.2.1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Under monochromatic incidence, an old marked component survives
precisely when one of its sites uses the corresponding new rail. -/
theorem preservesMark_eq_persists (b : Boundary) (m : Mask) (c : Choice) :
    mono b m c = true → preservesMark b m (graph b c) = persists b m c := by
  rcases m with ⟨a,b'⟩
  rcases c with ⟨x,y,z⟩
  cases b <;> cases a <;> cases b' <;> cases x <;> cases y <;> cases z
  all_goals first | cases ‹Bool› <;> decide | decide

theorem step_success_iff (b : Boundary) (m : Mask) (c : Choice) :
    (step b m c).isSome = true ↔ mono b m c = true ∧ persists b m c = true := by
  simp only [step]
  by_cases h : mono b m c = true
  · simp [h, preservesMark_eq_persists b m c h]
  · simp [h]

theorem pack_joined_red_iff (m : Mask) (w r : State) :
    (((pack m w r).marked false && (pack m w r).marked true &&
      (pack m w r).joined') = true) ↔ (m = (true,true) ∧ tiedState r = true) := by
  rw [pack_marked,pack_marked]
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> cases hr : tiedState r <;> simp [Mask.has,pack,hr,Boundary.joined']

theorem blocks_singleton_of_connected {A : Piece} (h : Connected A) : blocks A = {A} := by
  apply valid_unique (blocks_valid A)
  · constructor
    · intro a ha
      simpa using (Finset.mem_singleton.mp ha ▸ h)
    · intro a ha b hb _
      calc a = A := Finset.mem_singleton.mp ha
           _ = b := (Finset.mem_singleton.mp hb).symm
  · rw [edges_blocks]
    ext e
    simp [mem_edges]

theorem connected_of_blocks_card_one {A : Piece} (h : (blocks A).card = 1) :
    Connected A := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
  have he : A = a := by
    rw [← edges_blocks A,ha]
    ext e
    simp [mem_edges]
  exact he.symm ▸ (blocks_valid A).1 a (ha ▸ Finset.mem_singleton_self a)

theorem tied_of_connected {A : Piece} {x y : Site} (hA : Connected A)
    (hx : usesSite A x) (hy : usesSite A y) : tied A x y := by
  have ha : A ∈ blocks A := by rw [blocks_singleton_of_connected hA]; exact Finset.mem_singleton_self _
  exact ⟨(part_eq ha hx).trans (part_eq ha hy).symm,
    fun e => Finset.nonempty_iff_ne_empty.mp hA.nonempty ((part_eq ha hx).symm ▸ e)⟩

theorem tiedState_observe_iff {A : Piece} {x y : Site} :
    tiedState (observe A x y) = true ↔ tied A x y := by
  classical
  unfold observe
  split <;> simp_all [tiedState]

noncomputable def maskAt (A : Piece) (n : ℕ) : Mask := by
  classical
  exact (decide (usesSite A (n,false)), decide (usesSite A (n,true)))

theorem maskAt_has {A : Piece} {n : ℕ} {r : Bool} :
    (maskAt A n).has r = true ↔ usesSite A (n,r) := by
  classical
  cases r <;> simp [maskAt,Mask.has]

theorem maskAt_empty_iff {A : Piece} {n : ℕ} :
    maskAt A n = (false,false) ↔ ∀ r : Bool, ¬ usesSite A (n,r) := by
  constructor
  · intro h r hn
    have hm := maskAt_has.mpr hn
    rw [h] at hm
    cases r <;> contradiction
  · intro h
    apply Prod.ext
    · by_contra! hb
      have ht : (maskAt A n).has false = true := by
        cases hs : (maskAt A n).has false <;> simp_all [Mask.has]
      exact h false (maskAt_has.mp ht)
    · by_contra! hb
      have ht : (maskAt A n).has true = true := by
        cases hs : (maskAt A n).has true <;> simp_all [Mask.has]
      exact h true (maskAt_has.mp ht)

theorem prefix_proper_of_uses_next {A : Piece} {n : ℕ}
    (h : ∃ r : Bool, usesSite A (n+1,r)) : prefixEdges A n ≠ A := by
  rintro he
  obtain ⟨r,e,hm,ht⟩ := h
  have he' : e ∈ prefixEdges A n := he.symm ▸ hm
  obtain ⟨_,h₁,h₂⟩ := mem_prefixEdges.mp he'
  rcases ht with ht|ht
  · rw [ht] at h₁
    omega
  · rw [ht] at h₂
    omega

theorem prefix_full_at_exit {A : Piece} {n N : ℕ} (hA : A ⊆ grid N) (hc : Connected A)
    (h₁ : ∃ r : Bool, usesSite A (n,r))
    (h₂ : ∀ r : Bool, ¬ usesSite A (n+1,r)) :
    prefixEdges A n = A := by
  apply Finset.Subset.antisymm (prefixEdges_subset A n)
  intro e he
  have he' := grid_edge_column_step (hA he)
  by_cases h : n < e.2.1
  · have hh := connected_column_convex hA hc (Nat.le_succ n) h h₁
      ⟨e.2.2, e, he, Or.inr (Prod.eta _)⟩
    obtain ⟨r,hr⟩ := hh
    exact False.elim (h₂ r hr)
  · have h' : e.2.1 ≤ n := by omega
    exact mem_prefixEdges.mpr ⟨he,he'.1.trans h',h'⟩

/-- Each old marked site either has the outgoing red rail or is connected
to the other old site, which has an outgoing red rail. The prefix can omit
red edges incident to a marked site, in which case its rail is forced. -/
theorem old_mark_continues {A : Piece} {n N : ℕ} {r : Bool}
    (hA : A ⊆ grid N) (hc : Connected A)
    (hnext : ∃ r : Bool, usesSite A (n+1,r)) (hmark : usesSite A (n,r)) :
    rail n r ∈ A ∨
      (tied (prefixEdges A n) (n,false) (n,true) ∧ rail n (!r) ∈ A) := by
  by_cases hlocal : usesSite (prefixEdges A n) (n,r)
  · obtain ⟨e,he,hv⟩ := hlocal
    rw [← edges_blocks (prefixEdges A n)] at he
    obtain ⟨d,hd,he⟩ := mem_edges.mp he
    obtain ⟨q,hq,hrail⟩ := prefix_block_has_rail hA hc hd (prefix_proper_of_uses_next hnext)
    by_cases hqr : q = r
    · exact Or.inl (hqr ▸ hrail)
    · have hr1 := part_eq hd (show usesSite d (n,r) from ⟨e,he,hv⟩)
      have hq1 := part_eq hd hq
      have hdne := Finset.nonempty_iff_ne_empty.mp ((blocks_valid _).1 _ hd).nonempty
      cases q <;> cases r <;> simp_all only [not_true_eq_false, Bool.not_true,
        Bool.not_false]
      · exact Or.inr ⟨⟨hq1.trans hr1.symm, hq1.symm ▸ hdne⟩, trivial⟩
      · exact Or.inr ⟨⟨hr1.trans hq1.symm, hr1.symm ▸ hdne⟩, trivial⟩
  · obtain ⟨e,he,hv⟩ := hmark
    have hn : e ∉ prefixEdges A n := fun h => hlocal ⟨e,h,hv⟩
    have hc' := grid_edge_column_step (hA he)
    have hn' : n < e.2.1 := by
      by_contra! hl
      exact hn (mem_prefixEdges.mpr ⟨he,hc'.1.trans hl,hl⟩)
    have ht : e.1 = (n,r) := hv.resolve_right (fun hr => (Nat.ne_of_gt hn') (congrArg Prod.fst hr))
    have hr := grid_edge_crossing (hA he) (by rw [ht]) hn'
    rw [ht] at hr
    exact Or.inl (hr ▸ he)

#print axioms old_mark_continues

end LadderMark
