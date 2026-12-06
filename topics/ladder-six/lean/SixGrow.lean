import SixObserve
import SixInsert

namespace Six
open scoped Classical
noncomputable section
variable {A : Piece} {x y z : Site}

theorem merged_block (A : Piece) (x y : Site) :
    merged A x y ∈ blocks (insert (x,y) A) := by
  rw [blocks_insert]
  exact Finset.mem_insert_self _ _

theorem merged_left (A : Piece) (x y : Site) :
    part (insert (x,y) A) x = merged A x y :=
  part_eq (merged_block A x y) ⟨_,merged_mem,Or.inl rfl⟩

theorem merged_right (A : Piece) (x y : Site) :
    part (insert (x,y) A) y = merged A x y :=
  part_eq (merged_block A x y) ⟨_,merged_mem,Or.inr rfl⟩

theorem small_insert (s : ℕ) (A : Piece) (x y : Site) :
    Small s (blocks (insert (x,y) A)) ↔ Small s (blocks A) ∧ (merged A x y).card ≤ s := by
  constructor
  · intro h
    refine ⟨?_, h _ (merged_block A x y)⟩
    intro a ha
    have hs : a ⊆ edges (blocks (insert (x,y) A)) := by
      rw [edges_blocks]
      exact (block_subset ha).trans (Finset.subset_insert _ _)
    obtain ⟨b,hb,hsb⟩ := ((blocks_valid A).1 _ ha).subset_component (blocks_valid _) hs
    exact (Finset.card_le_card hsb).trans (h _ hb)
  · rintro ⟨h,hsize⟩ b hb
    rw [blocks_insert] at hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact hsize
    · exact h _ (mem_rest.mp hb).2.2

theorem merged_size (he : (x,y) ∉ A) :
    (merged A x y).card = (part A x ∪ part A y).card + 1 := by
  exact Finset.card_insert_of_notMem (fun hm =>
    he ((Finset.union_subset (part_subset A x) (part_subset A y)) hm))

theorem growth_link (he : (x,y) ∉ A) (s : ℕ) :
    observe (insert (x,y) A) x y = (observe A x y).link ∧
    rest (insert (x,y) A) x y = rest A x y ∧
    ((observe A x y).link.cap s = true ↔ (merged A x y).card ≤ s) := by
  have ht : tied (insert (x,y) A) x y := by
    rw [tied, merged_left, merged_right]
    exact ⟨rfl,Finset.nonempty_iff_ne_empty.mp ⟨_,merged_mem⟩⟩
  have h : (observe A x y).link = .joint (merged A x y).card := by
    rw [observe, merged_size he]
    split
    · rename_i h
      rw [h.1, Finset.union_idempotent]; rfl
    · rename_i h
      rw [card_union_parts h]; rfl
  rw [h, observe, if_pos ht, merged_left]
  refine ⟨rfl, ?_, by simp [State.cap]⟩
  rw [rest]
  rw [blocks_insert, merged_left, merged_right]
  simp [Finset.erase_insert (merged_not_mem_rest A x y),
        Finset.erase_eq_of_notMem (merged_not_mem_rest A x y)]

theorem rail_other (e : y ≠ x) (hz : ¬ usesSite A z) (hyz : y ≠ z) (h : ¬ tied A x y) :
    part (insert (x,z) A) y = part A y := by
  by_cases h0 : part A y = ∅
  · rw [h0]
    apply part_empty
    rintro ⟨f,hf,ht⟩
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact ht.elim (fun he => e he.symm) (fun he => hyz he.symm)
    · have hf' := hf
      rw [← edges_blocks A] at hf'
      obtain ⟨a,ha,hf''⟩ := mem_edges.mp hf'
      have ha' := part_eq ha (show usesSite a y from ⟨f,hf'',ht⟩)
      rw [← ha', h0] at ha
      exact empty_not_mem A ha
  apply part_eq _ (part_uses h0)
  rw [blocks_insert]
  apply Finset.mem_insert_of_mem
  rw [mem_rest, part_empty hz]
  exact ⟨h0, fun he => h ⟨he.symm, he.symm ▸ h0⟩,part_mem h0⟩

theorem rail_fresh (x : Site) (hz : ¬ usesSite A z) : (x,z) ∉ A :=
  fun h => hz ⟨_,h,Or.inr rfl⟩

theorem rail_state (hyx : y ≠ x) (hyz : y ≠ z) (hz : ¬ usesSite A z) :
    observe (insert (x,z) A) z y = ((observe A x y).slide true).1 := by
  have hs : (merged A x z).card = (part A x).card + 1 := by
    rw [merged_size (rail_fresh x hz), part_empty hz, Finset.union_empty]
  by_cases h : tied A x y
  · have hu : usesSite (part A x) y := by
      rw [h.1]
      exact part_uses (h.1 ▸ h.2)
    obtain ⟨e,he,ht⟩ := hu
    have ey : part (insert (x,z) A) y = merged A x z :=
      part_eq (merged_block A x z)
        ⟨e, Finset.mem_insert_of_mem (Finset.mem_union_left _ he),ht⟩
    have hn : tied (insert (x,z) A) z y := by
      rw [tied, merged_right, ey]
      exact ⟨rfl,Finset.nonempty_iff_ne_empty.mp ⟨_,merged_mem⟩⟩
    rw [observe, if_pos hn, merged_right, hs, observe, if_pos h]
    rfl
  · have ey := rail_other hyx hz hyz h
    have hn : ¬ tied (insert (x,z) A) z y := by
      intro ht
      have e := ht.1
      rw [merged_right, ey] at e
      exact rail_fresh x hz (part_subset A y (e ▸ (merged_mem (A := A) (x := x) (y := z))))
    rw [observe, if_neg hn, merged_right, hs, ey, observe, if_neg h]
    rfl

theorem rail_rest (hyx : y ≠ x) (hyz : y ≠ z) (hz : ¬ usesSite A z) :
    (rest (insert (x,z) A) z y).card = (rest A x y).card := by
  have h := finish_count (insert (x,z) A) z y
  rw [rail_state hyx hyz hz, blocks_insert, Finset.card_insert_of_notMem
    (merged_not_mem_rest A x z)] at h
  have he : (rest A x z).card = ((blocks A).erase (part A x)).card := by
    rw [rest_comm, rest, part_empty hz, Finset.erase_eq_of_notMem (empty_not_mem A)]
  rw [he, release A y x, rest_comm A y x, observe_flip A x y] at h
  have g (u : State) :
      (u.flip.slide false).2 + 1 = (u.slide true).1.finish := by
    cases u with
    | joint => rfl
    | split a b => simp [State.flip, State.slide, State.finish, Nat.add_comm]
  rw [Nat.add_assoc, g] at h
  exact (Nat.add_right_cancel h).symm

theorem rail_cap (s : ℕ) (h : Small s (blocks A)) (hz : ¬ usesSite A z) (x y : Site) :
    ((observe A x y).slide true).1.cap s = true ↔ (merged A x z).card ≤ s := by
  rw [merged_size (rail_fresh x hz), part_empty hz, Finset.union_empty, observe]
  have hb := part_bounded h y
  split <;> simp [State.slide, State.cap, hb]

end
end Six
