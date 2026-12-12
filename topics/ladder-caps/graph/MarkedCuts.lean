import MarkedColors
import SixConnectivity

open scoped Classical

namespace Six

/-- A ladder edge is nondecreasing in column and crosses at most one cut. -/
theorem grid_edge_column_step {n : ℕ} {e : Edge} (he : e ∈ grid n) :
    e.1.1 ≤ e.2.1 ∧ e.2.1 ≤ e.1.1 + 1 := by
  induction n with
  | zero => simp [grid] at he
  | succ n ih =>
    cases n with
    | zero =>
      simp [grid] at he
      subst e
      simp [rung]
    | succ n =>
      simp only [grid, Finset.mem_insert] at he
      rcases he with rfl | rfl | rfl | he
      · simp [rung]
      · simp [rail]
      · simp [rail]
      · exact ih he

/-- The only ladder edge crossing from column j to its right at a
fixed row is the rail from that vertex. -/
theorem grid_edge_crossing {n j : ℕ} {e : Edge} (he : e ∈ grid n)
    (h₁ : e.1.1 ≤ j) (h₂ : j < e.2.1) :
    e = rail j e.1.2 := by
  induction n with
  | zero => simp [grid] at he
  | succ n ih =>
    cases n with
    | zero =>
      simp [grid] at he
      subst e
      simp [rung] at h₁ h₂
    | succ n =>
      simp only [grid, Finset.mem_insert] at he
      rcases he with rfl | rfl | rfl | he
      · simp [rung] at h₁ h₂
        omega
      · have h : n = j := by simp [rail] at h₁ h₂; omega
        subst j
        rfl
      · have h : n = j := by simp [rail] at h₁ h₂; omega
        subst j
        rfl
      · exact ih he

/-- The selected edges with both endpoints in columns at most j. -/
def prefixEdges (a : Piece) (j : ℕ) : Piece :=
  a.filter fun e => e.1.1 ≤ j ∧ e.2.1 ≤ j

theorem mem_prefixEdges {a : Piece} {j : ℕ} {e : Edge} :
    e ∈ prefixEdges a j ↔ e ∈ a ∧ e.1.1 ≤ j ∧ e.2.1 ≤ j := Finset.mem_filter

theorem prefixEdges_subset (a : Piece) (j : ℕ) : prefixEdges a j ⊆ a :=
  Finset.filter_subset _ _

private theorem col_le_of_prefix {a : Piece} {j : ℕ} {e : Edge} {v : Site}
    (he : e ∈ prefixEdges a j) (hv : touches e v) : v.1 ≤ j := by
  obtain ⟨_,h₁,h₂⟩ := mem_prefixEdges.mp he
  rcases hv with rfl | rfl <;> assumption

private theorem col_ge_of_not_prefix {a : Piece} {j n : ℕ} {e : Edge} {v : Site}
    (hAB : a ⊆ grid n) (he : e ∈ a) (hn : e ∉ prefixEdges a j)
    (hv : touches e v) : j ≤ v.1 := by
  obtain ⟨h₁,h₂⟩ := grid_edge_column_step (hAB he)
  have hh : j < e.2.1 := by
    by_contra! h
    exact hn (mem_prefixEdges.mpr ⟨he,h₁.trans h,h⟩)
  rcases hv with rfl | rfl <;> omega

/-- Every nonempty component of a proper prefix of a connected selected
edge set has an outgoing selected rail at the cut. -/
theorem prefix_block_has_rail {a d : Piece} {j n : ℕ}
    (hsub : a ⊆ grid n) (hconn : Connected a)
    (hd : d ∈ blocks (prefixEdges a j)) (hproper : prefixEdges a j ≠ a) :
    ∃ r : Bool, usesSite d (j,r) ∧ rail j r ∈ a := by
  by_contra! h
  have hs := block_subset hd
  have hc := (connected_iff_noCut a).mp hconn
  have heq : d = a := hc.2 d (hs.trans (prefixEdges_subset a j))
    ((blocks_valid _).1 _ hd).nonempty (by
      intro e he f hf v ht hv
      by_cases hfp : f ∈ prefixEdges a j
      · rw [← edges_blocks (prefixEdges a j)] at hfp
        obtain ⟨b,hb,fb⟩ := mem_edges.mp hfp
        have heq : d = b := (blocks_valid _).2 _ hd _ hb ⟨v,⟨e,he,ht⟩,⟨f,fb,hv⟩⟩
        rwa [heq]
      · have hle := col_le_of_prefix (hs he) ht
        have ha := col_ge_of_not_prefix hsub hf hfp hv
        obtain ⟨i,r⟩ := v
        have hi : i = j := Nat.le_antisymm hle ha
        subst i
        have hh : j < f.2.1 := by
          by_contra! hm
          exact hfp (mem_prefixEdges.mpr
            ⟨hf, (grid_edge_column_step (hsub hf)).1.trans hm,hm⟩)
        have hl : f.1 = (j,r) := hv.resolve_right (fun eq =>
          (Nat.ne_of_gt hh) (congrArg Prod.fst eq))
        have hf' := grid_edge_crossing (hsub hf) (by rw [hl]) hh
        rw [hl] at hf'
        exact False.elim (h r ⟨e,he,ht⟩ (hf' ▸ hf)))
  exact hproper (Finset.Subset.antisymm (prefixEdges_subset a j) (heq ▸ hs))

theorem prefix_block_touches_cut {a d : Piece} {j n : ℕ}
    (hsub : a ⊆ grid n) (hconn : Connected a)
    (hd : d ∈ blocks (prefixEdges a j)) (hproper : prefixEdges a j ≠ a) :
    ∃ r : Bool, usesSite d (j,r) := by
  obtain ⟨r,hr,_⟩ := prefix_block_has_rail hsub hconn hd hproper
  exact ⟨r,hr⟩

/-- The columns containing endpoints of a connected nonempty selected
edge set form an integer interval. -/
theorem connected_column_convex {a : Piece} {n i j k : ℕ}
    (hsub : a ⊆ grid n) (hconn : Connected a)
    (hi : i ≤ j) (hj : j ≤ k)
    (left : ∃ r : Bool, usesSite a (i,r))
    (right : ∃ r : Bool, usesSite a (k,r)) :
    ∃ r : Bool, usesSite a (j,r) := by
  by_cases hik : j = k
  · rwa [hik]
  obtain ⟨r,e,he,hev⟩ := left
  obtain ⟨q,f,hf,hfv⟩ := right
  by_cases hep : e ∈ prefixEdges a j
  · have hproper : prefixEdges a j ≠ a := by
      intro h
      have hc := col_le_of_prefix (h ▸ hf) hfv
      omega
    have hmem : e ∈ edges (blocks (prefixEdges a j)) := by rwa [edges_blocks]
    obtain ⟨b,hb,_⟩ := mem_edges.mp hmem
    obtain ⟨w,hw⟩ := prefix_block_touches_cut hsub hconn hb hproper
    obtain ⟨d, hd, hv⟩ := hw
    exact ⟨w,d,prefixEdges_subset a j (block_subset hb hd),hv⟩
  · have hj' := col_ge_of_not_prefix hsub he hep hev
    have eij : i = j := Nat.le_antisymm hi hj'
    subst i
    exact ⟨r,e,he,hev⟩

#print axioms prefix_block_touches_cut
#print axioms connected_column_convex

end Six
