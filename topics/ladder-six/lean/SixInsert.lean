import SixParts

namespace Six
open scoped Classical

theorem merged_mem {A : Piece} {x y : Site} :
    (x,y) ∈ merged A x y := Finset.mem_insert_self _ _

theorem merged_connected (A : Piece) (x y : Site) : Connected (merged A x y) := by
  have extend {a : Piece} {v : Site} (hc : Connected a) (hv : usesSite a v)
      {b : Piece} (hd : Connected b) (hw : usesSite b v) : Connected (a ∪ b) :=
    Connected.join hc hd ⟨v, hv, hw⟩
  have hx : usesSite ({(x,y)} : Piece) x := ⟨(x,y), by simp, Or.inl rfl⟩
  have hy : usesSite ({(x,y)} : Piece) y := ⟨(x,y), by simp, Or.inr rfl⟩
  have hleft : Connected (({(x,y)} : Piece) ∪ part A x) := by
    rcases part_cases A x with h | ⟨h, hu⟩
    · simpa [h] using Connected.one (x,y)
    · exact extend (Connected.one (x,y)) hx ((blocks_valid A).1 _ h) hu
  have hright : Connected ((({(x,y)} : Piece) ∪ part A x) ∪ part A y) := by
    rcases part_cases A y with h | ⟨h, hu⟩
    · simpa [h] using hleft
    · obtain ⟨e, he, hey⟩ := hy
      exact extend hleft ⟨e, Finset.mem_union_left _ he, hey⟩ ((blocks_valid A).1 _ h) hu
  simpa [merged, Finset.union_assoc] using hright

theorem merged_not_meets_rest {A b : Piece} {x y : Site} (hb : b ∈ rest A x y) :
    ¬ meets (merged A x y) b := by
  obtain ⟨hby, hbx, hbA⟩ := mem_rest.mp hb
  rintro ⟨v, ⟨e, he, hev⟩, hv⟩
  rcases Finset.mem_insert.mp he with rfl | he
  · rcases hev with rfl | rfl
    · exact hbx (part_eq hbA hv).symm
    · exact hby (part_eq hbA hv).symm
  have separate {w : Site} (hew : e ∈ part A w) (hbw : b ≠ part A w) : False := by
    have hn : part A w ≠ ∅ := by
      intro h
      simp [h] at hew
    exact hbw ((blocks_valid A).2 b hbA _ (part_mem hn) ⟨v, hv, ⟨e, hew, hev⟩⟩)
  exact (Finset.mem_union.mp he).elim (fun h => separate h hbx) (fun h => separate h hby)

theorem merged_not_mem_rest (A : Piece) (x y : Site) : merged A x y ∉ rest A x y := by
  intro h
  exact merged_not_meets_rest h (meets_self (merged_connected A x y).nonempty)

private theorem insert_merged_valid (A : Piece) (x y : Site) :
    Valid (insert (merged A x y) (rest A x y)) := by
  constructor
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact merged_connected A x y
    · exact (blocks_valid A).1 a (mem_rest.mp ha).2.2
  · intro a ha b hb hm
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · rfl
      · exact (merged_not_meets_rest hb hm).elim
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · obtain ⟨v, hva, hvb⟩ := hm
        exact (merged_not_meets_rest ha ⟨v, hvb, hva⟩).elim
      · exact (blocks_valid A).2 a (mem_rest.mp ha).2.2 b (mem_rest.mp hb).2.2 hm

private theorem edges_insert_merged (A : Piece) (x y : Site) :
    edges (insert (merged A x y) (rest A x y)) = insert (x,y) A := by
  ext e
  constructor
  · intro he
    obtain ⟨b, hb, heb⟩ := mem_edges.mp he
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rcases Finset.mem_insert.mp heb with rfl | heb
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((Finset.mem_union.mp heb).elim
          (fun h => part_subset A x h) (fun h => part_subset A y h))
    · exact Finset.mem_insert_of_mem (block_subset (mem_rest.mp hb).2.2 heb)
  · intro he
    let M := merged A x y
    let R := rest A x y
    have toMerged (he : e ∈ M) : e ∈ edges (insert M R) :=
      mem_edges.mpr ⟨M, Finset.mem_insert_self _ _, he⟩
    rcases Finset.mem_insert.mp he with rfl | he
    · exact toMerged merged_mem
    · rw [← edges_blocks A] at he
      obtain ⟨b, hb, heb⟩ := mem_edges.mp he
      by_cases hx : b = part A x
      · subst b
        exact toMerged (Finset.mem_insert_of_mem (Finset.mem_union_left _ heb))
      by_cases hy : b = part A y
      · subst b
        exact toMerged (Finset.mem_insert_of_mem (Finset.mem_union_right _ heb))
      exact mem_edges.mpr ⟨b, Finset.mem_insert_of_mem (mem_rest.mpr ⟨hy, hx, hb⟩), heb⟩

theorem blocks_insert (A : Piece) (x y : Site) :
    blocks (insert (x,y) A) = insert (merged A x y) (rest A x y) :=
  valid_unique (blocks_valid _) (insert_merged_valid A x y)
    ((edges_blocks _).trans (edges_insert_merged A x y).symm)

end Six
