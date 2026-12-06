import SixParts
import SixState

namespace Six
open scoped Classical
noncomputable section

def tied (A : Piece) (x y : Site) : Prop := part A x = part A y ∧ part A x ≠ ∅

def observe (A : Piece) (x y : Site) : State :=
  if tied A x y then .joint (part A x).card else .split (part A x).card (part A y).card

theorem tied_comm (A : Piece) (x y : Site) : tied A x y ↔ tied A y x := by
  unfold tied
  constructor <;> rintro ⟨e,h⟩ <;> exact ⟨e.symm,e ▸ h⟩

theorem observe_flip (A : Piece) (x y : Site) :
    observe A y x = (observe A x y).flip := by
  unfold observe
  rw [tied_comm A y x]
  split
  · rename_i h
    rw [h.1]; rfl
  · rfl

theorem rest_comm (A : Piece) (x y : Site) : rest A x y = rest A y x := by
  ext a
  simp only [mem_rest, and_left_comm]

theorem part_empty {A : Piece} {x : Site} (h : ¬ usesSite A x) : part A x = ∅ := by
  by_contra he
  obtain ⟨e,he',hu⟩ := part_uses he
  exact h ⟨e,part_subset A x he',hu⟩

theorem part_bounded {A : Piece} {s : ℕ} (h : Small s (blocks A)) (x : Site) :
    (part A x).card ≤ s := by
  rcases part_cases A x with e|e
  · simp [e]
  · exact h _ e.1

theorem unequal_blocks {A a b : Piece} (ha : a ∈ blocks A) (hb : b ∈ blocks A)
    (h : a ≠ b) : Disjoint a b := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact h ((blocks_valid A).2 _ ha _ hb ⟨e.1,⟨e,he,Or.inl rfl⟩,⟨e,hf,Or.inl rfl⟩⟩)

theorem card_union_parts {A : Piece} {x y : Site} (h : ¬ tied A x y) :
    (part A x ∪ part A y).card = (part A x).card + (part A y).card := by
  by_cases hx : part A x = ∅
  · simp [hx]
  by_cases hy : part A y = ∅
  · simp [hy]
  exact Finset.card_union_of_disjoint (unequal_blocks (part_mem hx) (part_mem hy)
    (fun e => h ⟨e,hx⟩))

theorem card_erase_part (A : Piece) (x : Site) :
    (blocks A).card = ((blocks A).erase (part A x)).card +
      (if (part A x).card = 0 then 0 else 1) := by
  by_cases hx : part A x = ∅
  · simp [hx, Finset.erase_eq_of_notMem (empty_not_mem A)]
  simp only [Finset.card_eq_zero, if_neg hx]
  exact (Finset.card_erase_add_one (part_mem hx)).symm

theorem release (A : Piece) (x y : Site) :
    ((blocks A).erase (part A y)).card =
      (rest A x y).card + ((observe A x y).slide false).2 := by
  rw [rest_comm, rest, observe]
  split
  · rename_i h
    simp [h.1, State.slide]
  · rename_i h
    by_cases hx : part A x = ∅
    · have e : (∅ : Piece) ∉ (blocks A).erase (part A y) :=
        fun hm => empty_not_mem A (Finset.mem_erase.mp hm).2
      simp [hx, State.slide, Finset.erase_eq_of_notMem e]
    · have hm : part A x ∈ (blocks A).erase (part A y) :=
        Finset.mem_erase.mpr ⟨fun he => h ⟨he,hx⟩,part_mem hx⟩
      simp only [State.slide, Finset.card_eq_zero, if_neg hx]
      exact (Finset.card_erase_add_one hm).symm

theorem finish_count (A : Piece) (x y : Site) :
    (blocks A).card = (rest A x y).card + (observe A x y).finish := by
  rw [card_erase_part A y, release A x y, observe]
  split
  · rename_i h
    have hy : part A y ≠ ∅ := h.1 ▸ h.2
    simp [State.slide, State.finish, hy]
  · simp [State.slide, State.finish, Nat.add_assoc]

theorem forget {A : Piece} {z : Site} (hz : ¬ usesSite A z) (x y : Site) :
    observe A z y = ((observe A x y).slide false).1 ∧
    (rest A z y).card = (rest A x y).card + ((observe A x y).slide false).2 := by
  have ez := part_empty hz
  constructor
  · rw [observe, if_neg (fun h => h.2 ez), ez, observe]
    split
    · rename_i h
      rw [h.1]; rfl
    · rfl
  · rw [← release, rest, ez, Finset.erase_eq_of_notMem (empty_not_mem A)]

end
end Six
