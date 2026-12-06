import SixParts

namespace Six

/-- No nonempty proper subset of edges is isolated from all the remaining edges. -/
def NoCut (A : Piece) : Prop :=
  A.Nonempty ∧ ∀ B : Piece, B ⊆ A → B.Nonempty →
    (∀ e ∈ B, ∀ f ∈ A, ∀ v, touches e v → touches f v → f ∈ B) → B = A

private theorem Connected.propagate {A : Piece} (h : Connected A) (B : Piece)
    (closed : ∀ e ∈ B, ∀ f ∈ A, ∀ v, touches e v → touches f v → f ∈ B)
    (seed : ∃ e ∈ A, e ∈ B) : A ⊆ B := by
  induction h with
  | one e =>
    obtain ⟨f,hf,hb⟩ := seed
    rw [Finset.mem_singleton.mp hf] at hb
    exact Finset.singleton_subset_iff.mpr hb
  | @join a b _ _ meet ia ib =>
    obtain ⟨v,⟨i,hi,ti⟩,⟨j,hj,tj⟩⟩ := meet
    have left := ia (fun e he f hf => closed e he f (Finset.mem_union_left _ hf))
    have right := ib (fun e he f hf => closed e he f (Finset.mem_union_right _ hf))
    obtain ⟨e,he,hm⟩ := seed
    rcases Finset.mem_union.mp he with ha|hb
    · have la := left ⟨e,ha,hm⟩
      exact Finset.union_subset la (right ⟨j,hj,closed i (la hi) j
        (Finset.mem_union_right _ hj) v ti tj⟩)
    · have rb := right ⟨e,hb,hm⟩
      exact Finset.union_subset (left ⟨i,hi,closed j (rb hj) i
        (Finset.mem_union_left _ hi) v tj ti⟩) rb

theorem connected_iff_noCut (A : Piece) : Connected A ↔ NoCut A := by
  constructor
  · intro h
    refine ⟨h.nonempty, ?_⟩
    rintro B hs ⟨e,he⟩ hc
    exact Finset.Subset.antisymm hs (h.propagate B hc ⟨e,hs he,he⟩)
  · rintro ⟨⟨e,he⟩,h⟩
    rw [← edges_blocks A] at he
    obtain ⟨B,hb,_⟩ := mem_edges.mp he
    have hc := (blocks_valid A).1 B hb
    have eq : B = A := by
      apply h B (block_subset hb) hc.nonempty
      intro i hi j hj v ti tj
      rw [← edges_blocks A] at hj
      obtain ⟨C,hm,hj⟩ := mem_edges.mp hj
      have eq := (blocks_valid A).2 B hb C hm ⟨v,⟨i,hi,ti⟩,⟨j,hj,tj⟩⟩
      rwa [eq]
    rwa [← eq]

end Six
