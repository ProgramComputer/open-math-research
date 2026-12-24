import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-! Finite simple graphs given by their edge sets. The vertex type need not be
finite, because only endpoints of a finite edge set occur in the statement. -/
namespace Tuza
open Finset
variable {V : Type*} [DecidableEq V]

abbrev Edges (V : Type*) := Finset (Finset V)
abbrev Family (V : Type*) := Finset (Edges V)

def Simple (G : Edges V) : Prop := ∀ e ∈ G, e.card = 2

def tri (u v x : V) : Edges V := {{u,v},{u,x},{v,x}}

def Triangle (t : Edges V) : Prop :=
  ∃ u v x : V, u ≠ v ∧ u ≠ x ∧ v ≠ x ∧ t = tri u v x

def Cover (G C : Edges V) : Prop :=
  C ⊆ G ∧ ∀ t, Triangle t → t ⊆ G → ∃ e ∈ t, e ∈ C

def Packing (G : Edges V) (P : Family V) : Prop :=
  (∀ t ∈ P, Triangle t ∧ t ⊆ G) ∧
  (∀ t ∈ P, ∀ s ∈ P, t ≠ s → Disjoint t s)

def used (P : Family V) : Edges V := P.biUnion id

def Opt (G : Edges V) (P : Family V) : Prop :=
  Packing G P ∧ ∀ Q, Packing G Q → Q.card ≤ P.card

def Holds (G : Edges V) : Prop :=
  ∃ (P : Family V) (C : Edges V), Packing G P ∧ Cover G C ∧ C.card ≤ 2 * P.card

def MinimalFailure (G : Edges V) : Prop :=
  Simple G ∧ ¬ Holds G ∧ ∀ H : Edges V, H ⊂ G → Holds H

theorem packed_subset {G : Edges V} {P : Family V} (h : Packing G P) : used P ⊆ G :=
  biUnion_subset.mpr fun t ht => (h.1 t ht).2

theorem packing_up {H G : Edges V} {P : Family V} (h : Packing H P) (inc : H ⊆ G) :
    Packing G P :=
  ⟨fun t ht => ⟨(h.1 t ht).1, Subset.trans (h.1 t ht).2 inc⟩, h.2⟩

theorem buyBack {G C : Edges V} {a : Finset V} (ha : a ∈ G)
    (h : Cover (G.erase a) C) : Cover G (insert a C) := by
  refine ⟨insert_subset ha (Subset.trans h.1 (erase_subset ..)), ?_⟩
  intro t ht sub
  by_cases hta : a ∈ t
  · exact ⟨a, hta, mem_insert_self ..⟩
  have : t ⊆ G.erase a := subset_erase.mpr ⟨sub, hta⟩
  obtain ⟨e, he, hc⟩ := h.2 t ht this
  exact ⟨e, he, mem_insert_of_mem hc⟩

theorem putTriangle {G t : Edges V} {P : Family V} (h : Packing G P)
    (ht : Triangle t) (inc : t ⊆ G) (free : Disjoint t (used P)) :
    Packing G (insert t P) ∧ (insert t P).card = P.card + 1 := by
  have ok : ∀ s ∈ P, Disjoint t s := by
    intro s hs
    exact free.mono_right (show s ⊆ used P from
      fun e he => mem_biUnion.mpr ⟨s, hs, he⟩)
  have new : t ∉ P := by
    intro hmem
    obtain ⟨u, v, x, _, _, _, rfl⟩ := ht
    exact disjoint_left.mp (ok _ hmem) (mem_insert_self ..) (mem_insert_self ..)
  refine ⟨⟨?_, ?_⟩, card_insert_of_notMem new⟩
  · intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact ⟨ht, inc⟩
    · exact h.1 s hs
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | haP <;> rcases mem_insert.mp hb with rfl | hbP
    · exact (hab rfl).elim
    · exact ok _ hbP
    · exact (ok _ haP).symm
    · exact h.2 _ haP _ hbP hab

/-- In an edge-minimal failure any two different edges can both be omitted
from an optimum packing. The cover after two deletions proves optimality. -/
theorem avoidTwo {G : Edges V} (h : MinimalFailure G)
    {a b : Finset V} (ha : a ∈ G) (hb : b ∈ G) (hne : b ≠ a) :
    ∃ P, Opt G P ∧ Packing ((G.erase a).erase b) P := by
  have hm : b ∈ G.erase a := mem_erase.mpr ⟨hne, hb⟩
  have lt : (G.erase a).erase b ⊂ G := ssubset_trans (erase_ssubset hm) (erase_ssubset ha)
  obtain ⟨P, C, hp, hc, hle⟩ := h.2.2 _ lt
  refine ⟨P, ⟨packing_up hp lt.1, ?_⟩, hp⟩
  intro Q hq
  have upper := buyBack ha (buyBack hm hc)
  by_contra! hf
  have h1 := card_insert_le b C
  have h2 := card_insert_le a (insert b C)
  exact h.2.1 ⟨Q, _, hq, upper, by omega⟩

end Tuza
