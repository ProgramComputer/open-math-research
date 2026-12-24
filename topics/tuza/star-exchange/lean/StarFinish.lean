import StarQuestion
import StarExchange

namespace Tuza
open Finset
variable {V : Type} [DecidableEq V] {G : Edges V}
  {u v : V} {P Q : Family V}

def changedAt (a : V) (P Q : Family V) : Edges V :=
  (row a P \ row a Q) ∪ (row a Q \ row a P)

theorem changedAt_card (a : V) :
    (changedAt a P Q).card = distance (row a P) (row a Q) := by
  apply card_union_of_disjoint
  exact disjoint_of_subset_left sdiff_subset disjoint_sdiff

theorem changedAt_sub (a : V) (ha : a = u ∨ a = v) :
    changedAt a P Q ⊆ Changed u v P Q := by
  intro e he
  simp only [changedAt, row, mem_union, mem_sdiff, mem_filter] at he
  simp only [Changed, coordinates, mem_union, mem_sdiff, mem_filter]
  rcases ha with rfl | rfl <;> grind

theorem changedAt_incident {a : V} {e : Finset V} (h : e ∈ changedAt a P Q) :
    a ∈ e ∧ (e ∈ used P ∨ e ∈ used Q) := by
  simp only [changedAt, row, mem_union, mem_sdiff, mem_filter] at h
  grind

theorem separated (hg : Simple G) (huv : u ≠ v)
    (hp : Packing (G.erase {u,v}) P) (hq : Packing (G.erase {u,v}) Q) :
    Disjoint (changedAt u P Q) (changedAt v P Q) := by
  rw [disjoint_left]
  intro e he hf
  obtain ⟨ue,used_e⟩ := changedAt_incident he
  have ve := (changedAt_incident hf).1
  have sub : ({u,v} : Finset V) ⊆ e :=
    insert_subset ue (singleton_subset_iff.mpr ve)
  have present : e ∈ G.erase {u,v} := used_e.elim (@packed_subset _ _ _ _ hp e)
    (@packed_subset _ _ _ _ hq e)
  have pair := eq_of_subset_of_card_le sub (by rw [hg _ (mem_erase.mp present).2, card_pair huv])
  exact (mem_erase.mp present).1 pair.symm

theorem star_resolution : TwoStarClaim := by
  intro V inst G bad u v x huv hux hvx he ha hb
  have sub : tri u v x ⊆ G := insert_subset he (insert_subset ha (singleton_subset_iff.mpr hb))
  obtain ⟨one, two, obstruct⟩ := twoStarObstruction bad huv hux hvx sub
  refine ⟨one, two, ?_⟩
  intro P Q hp hq pa pb qa
  have inc : changedAt u P Q ∪ changedAt v P Q ⊆ Changed u v P Q :=
    union_subset (changedAt_sub u (.inl rfl)) (changedAt_sub v (.inr rfl))
  have size := card_le_card inc
  rw [card_union_of_disjoint (separated bad.1 huv hp.1 hq.1), changedAt_card, changedAt_card] at size
  exact le_trans (obstruct P hp ⟨pa,pb⟩ Q hq qa) size

#print axioms star_resolution
end Tuza
