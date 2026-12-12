import CapCorrection

open scoped Classical

namespace Six

noncomputable section

/-- A colored subset consists of selected edges in two vertex-disjoint colors.
The distinguished color is a connected nonempty edge set. It represents
the positive-edge part of the marked transfer. -/
def coloredSubsets (B : Piece) : Finset (Piece × Piece) :=
  (B.powerset ×ˢ B.powerset).filter fun (a, c) => Connected a ∧ ¬ meets a c

theorem mem_coloredSubsets {B a c : Piece} :
    (a,c) ∈ coloredSubsets B ↔ a ⊆ B ∧ c ⊆ B ∧ Connected a ∧ ¬ meets a c := by
  simp [coloredSubsets, and_assoc]

private theorem union_disjoint_of_not_meets {a c : Piece} (h : ¬ meets a c) :
    Disjoint a c := by
  apply Finset.disjoint_left.mpr
  intro e ha hc
  exact h ⟨e.1,⟨e,ha,Or.inl rfl⟩,⟨e,hc,Or.inl rfl⟩⟩

theorem blocks_union_of_marked {a c : Piece} (ha : Connected a) (h : ¬ meets a c) :
    blocks (a ∪ c) = insert a (blocks c) := by
  have hmeet {d : Piece} (hd : d ∈ blocks c) : ¬ meets a d :=
    fun hm => h (meets_mono hm (fun _ h => h) (block_subset hd))
  have hv : Valid (insert a (blocks c)) := by
    constructor
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact ha
      · exact (blocks_valid c).1 b hb
    · intro b hb d hd hm
      rcases Finset.mem_insert.mp hb with rfl|hb
      · rcases Finset.mem_insert.mp hd with rfl|hd
        · rfl
        · exact False.elim (hmeet hd hm)
      · rcases Finset.mem_insert.mp hd with hd|hd
        · subst d
          obtain ⟨v,hb',hd'⟩ := hm
          exact False.elim (hmeet hb ⟨v,hd',hb'⟩)
        · exact (blocks_valid c).2 b hb d hd hm
  apply valid_unique (blocks_valid _) hv
  rw [edges_blocks]
  ext e
  rw [Finset.mem_union, mem_edges]
  constructor
  · rintro (h | h)
    · exact ⟨a,Finset.mem_insert_self _ _,h⟩
    · rw [← edges_blocks c] at h
      obtain ⟨b,hb,he⟩ := mem_edges.mp h
      exact ⟨b,Finset.mem_insert_of_mem hb,he⟩
  · rintro ⟨b,hb,he⟩
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact Or.inl he
    · exact Or.inr (block_subset hb he)

theorem block_union_erase_of_marked {a c : Piece}
    (ha : Connected a) (h : ¬ meets a c) :
    (blocks (a ∪ c)).erase a = blocks c := by
  rw [blocks_union_of_marked ha h]
  have hm : a ∉ blocks c := by
    intro hm
    exact h (meets_mono (meets_self ha.nonempty) (fun _ h => h) (block_subset hm))
  exact Finset.erase_insert hm

theorem not_meets_sdiff_of_block {a A : Piece} (ha : a ∈ blocks A) :
    ¬ meets a (A \ a) := by
  rintro ⟨v,hav, e,he,hev⟩
  obtain ⟨hA, hna⟩ := Finset.mem_sdiff.mp he
  rw [← edges_blocks A] at hA
  obtain ⟨c,hc,hec⟩ := mem_edges.mp hA
  have h : a = c := (blocks_valid A).2 a ha c hc ⟨v,hav,⟨e,hec,hev⟩⟩
  exact hna (h ▸ hec)

theorem blocks_sdiff_of_marked {a A : Piece} (ha : a ∈ blocks A) :
    blocks (A \ a) = (blocks A).erase a := by
  have he : a ∪ (A \ a) = A := Finset.union_sdiff_of_subset (block_subset ha)
  nth_rw 2 [← he]
  exact (block_union_erase_of_marked ((blocks_valid _).1 _ ha)
    (not_meets_sdiff_of_block ha)).symm

/-- The marked component and the other selected edges are disjoint in both
vertices and edges. Taking their union and removing the marked component
recovers the other color. -/
theorem marked_sdiff_union {a c : Piece} (h : ¬ meets a c) :
    (a ∪ c) \ a = c := by
  ext e
  have he : ¬ (e ∈ a ∧ e ∈ c) := by
    rintro ⟨ha,hc⟩
    exact (Finset.disjoint_left.mp (union_disjoint_of_not_meets h)) ha hc
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- A literal choice of an edge subset and one of its nonempty components. -/
def markedSubsets (B : Piece) : Finset (Piece × Piece) :=
  (B.powerset.sigma blocks).image fun z => (z.1,z.2)

theorem mem_markedSubsets {B A a : Piece} :
    (A,a) ∈ markedSubsets B ↔ A ⊆ B ∧ a ∈ blocks A := by
  simp [markedSubsets]

/-- Reindex summation over a selected subset and its marked component by
the two colors. The summand may be any function of the marked edge count
and the unmarked component count. -/
theorem marked_sum_eq_coloredSubsets {R : Type*} [AddCommMonoid R] (B : Piece)
    (f : ℕ → ℕ → R) :
    (∑ A ∈ B.powerset, ∑ a ∈ blocks A, f a.card ((blocks A).erase a).card) =
      ∑ q ∈ coloredSubsets B, f q.1.card (blocks q.2).card := by
  calc
    _ = ∑ q ∈ B.powerset.sigma blocks, f q.2.card ((blocks q.1).erase q.2).card :=
        Finset.sum_sigma' _ _ (fun A a => f a.card ((blocks A).erase a).card)
    _ = ∑ q ∈ markedSubsets B, f q.2.card ((blocks q.1).erase q.2).card := by
      rw [markedSubsets, Finset.sum_image]
      intro i hi j hj e
      obtain ⟨i,it⟩ := i
      obtain ⟨j,jt⟩ := j
      simpa using e
    _ = _ := by
      apply Finset.sum_bij (fun q _ => (q.2,q.1 \ q.2))
      · rintro ⟨A,a⟩ h
        obtain ⟨hB,ha⟩ := mem_markedSubsets.mp h
        exact mem_coloredSubsets.mpr ⟨(block_subset ha).trans hB,
          Finset.sdiff_subset.trans hB, (blocks_valid _).1 _ ha, not_meets_sdiff_of_block ha⟩
      · rintro ⟨A,a⟩ h ⟨C,c⟩ j e
        obtain ⟨_,ha⟩ := mem_markedSubsets.mp h
        obtain ⟨_,hc⟩ := mem_markedSubsets.mp j
        have h₁ : a = c := congrArg Prod.fst e
        have h₂ : A \ a = C \ c := congrArg Prod.snd e
        have h₃ := Finset.union_sdiff_of_subset (block_subset ha)
        have h₄ := Finset.union_sdiff_of_subset (block_subset hc)
        subst c
        rw [h₂,h₄] at h₃
        exact Prod.ext h₃.symm rfl
      · rintro ⟨a,c⟩ h
        obtain ⟨ha,hc,hconn,hd⟩ := mem_coloredSubsets.mp h
        refine ⟨(a ∪ c,a), mem_markedSubsets.mpr ⟨Finset.union_subset ha hc,?_⟩,?_⟩
        · rw [blocks_union_of_marked hconn hd]
          exact Finset.mem_insert_self _ _
        · exact Prod.ext rfl (marked_sdiff_union hd)
      · rintro ⟨A,a⟩ h
        obtain ⟨_,ha⟩ := mem_markedSubsets.mp h
        dsimp
        rw [blocks_sdiff_of_marked ha]

theorem markedAtSize_eq_coloredSubsets (R : Type*) [Ring R] (B : Piece) (k : ℕ) :
    markedAtSize R B k =
      ∑ q ∈ coloredSubsets B,
        if q.1.card = k then (-1 : R) ^ (blocks q.2).card else 0 :=
  marked_sum_eq_coloredSubsets B (fun red white => if red = k then (-1 : R) ^ white else 0)

#print axioms marked_sum_eq_coloredSubsets
#print axioms markedAtSize_eq_coloredSubsets

end
end Six
