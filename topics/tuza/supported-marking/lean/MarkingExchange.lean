import MarkingStatement

/-!
# Exchanges

An exchange inserts a small packing Q and removes R. Among the other
owners, those that meet Q must move to pages. We choose one allowed page
per such owner. The index set consists of owners, even when one owner
accounts for several edges of Q.
-/

noncomputable section
namespace TuzaMarking
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {P Q R : Finset (Finset V)}
  {A B T U W : Finset V} {e : Sym2 V} {a b c : V}

structure Setup (G : SimpleGraph V) (P : Finset (Finset V)) : Prop where
  free : G.CliqueFree 4
  pack : Packing G P
  best : ∀ Q, Packing G Q → Q.card ≤ P.card

theorem side : s(a,b) ∈ sides T ↔ a ∈ T ∧ b ∈ T ∧ a ≠ b := by
  simp only [sides, Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mk_isDiag_iff]
  exact ⟨fun h => ⟨h.1 a (by simp), h.1 b (by simp), h.2⟩, fun h =>
    ⟨fun _ he => (Sym2.mem_iff.mp he).elim (fun he => he.symm ▸ h.1)
      (fun he => he.symm ▸ h.2.1), h.2.2⟩⟩

theorem sides_three (h : G.IsNClique 3 {a,b,c}) :
    sides {a,b,c} = {s(a,b),s(a,c),s(b,c)} := by
  obtain ⟨ab,ac,bc⟩ := SimpleGraph.is3Clique_triple_iff.mp h
  have := ab.ne
  have := ac.ne
  have := bc.ne
  ext e
  refine Sym2.inductionOn e fun x y => ?_
  simp only [side, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  grind

theorem nonempty_sides (h : G.IsNClique 3 T) : (sides T).Nonempty := by
  obtain ⟨a,b,c,ab,_,_,rfl⟩ := SimpleGraph.is3Clique_iff.mp h
  exact ⟨s(a,b),side.mpr ⟨by simp, by simp, ab.ne⟩⟩

theorem mem_support : e ∈ support P ↔ ∃ T ∈ P, e ∈ sides T := Finset.mem_biUnion

theorem Setup.edge (h : Setup G P) (he : e ∈ support P) : e ∈ G.edgeSet := by
  obtain ⟨T,ht,he⟩ := mem_support.mp he
  revert he
  refine Sym2.inductionOn e fun a b he => ?_
  obtain ⟨ha,hb,hn⟩ := side.mp he
  exact G.mem_edgeSet.mpr ((h.pack.1 T ht).isClique ha hb hn)

def Meet (T U : Finset V) : Prop := ∃ e ∈ sides T, e ∈ sides U

theorem Meet.symm (h : Meet T U) : Meet U T := by
  obtain ⟨e,he,hf⟩ := h
  exact ⟨e,hf,he⟩

theorem Meet.refl (h : G.IsNClique 3 T) : Meet T T := by
  obtain ⟨e,he⟩ := nonempty_sides h
  exact ⟨e,he,he⟩

theorem Meet.vertices (m : Meet T U) :
    ∃ a b, a ∈ T ∧ b ∈ T ∧ a ∈ U ∧ b ∈ U ∧ a ≠ b := by
  obtain ⟨e,he,hf⟩ := m
  revert he hf
  refine Sym2.inductionOn e fun a b he hf => ?_
  obtain ⟨ha,hb,hn⟩ := side.mp he
  exact ⟨a,b,ha,hb,(side.mp hf).1,(side.mp hf).2.1,hn⟩

theorem Setup.unique (h : Setup G P) (ht : T ∈ P) (hu : U ∈ P) (m : Meet T U) :
    T = U := by
  obtain ⟨e,he,hf⟩ := m
  exact h.pack.2 _ ht _ hu e he hf

theorem Page.only (p : Page G P T U) (hu : e ∈ sides U) (hp : e ∈ support P) :
    e ∈ sides T := by
  obtain ⟨_,b,hb,he⟩ := p
  have hm := Finset.mem_inter.mpr ⟨hu,hp⟩
  rw [he, Finset.mem_singleton] at hm
  exact hm.symm ▸ hb

theorem Page.avoids (p : Page G P T U) (h : Setup G P) (ht : T ∈ P)
    (hw : W ∈ P) (m : Meet U W) : T = W := by
  obtain ⟨e,he,hf⟩ := m
  exact h.pack.2 _ ht _ hw e (p.only he (mem_support.mpr ⟨_,hw,hf⟩)) hf

theorem pack_one (ht : G.IsNClique 3 T) : Packing G {T} := by simp [Packing,ht]

theorem pack_pair (ht : G.IsNClique 3 T) (hu : G.IsNClique 3 U) (hn : ¬Meet T U) :
    Packing G {T,U} ∧ ({T,U} : Finset (Finset V)).card = 2 := by
  have ne : T ≠ U := fun he => hn (he ▸ Meet.refl ht)
  refine ⟨⟨?_,?_⟩, by simp [ne]⟩
  · simp [ht,hu]
  · intro X hx Y hy e he hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact (hn ⟨e,he,hf⟩).elim
    · exact (hn ⟨e,hf,he⟩).elim
    · rfl

/-- Changing every touched owner to one of the allowed pages, then adding
Q, cannot yield more triangles than the original packing. -/
theorem Setup.exchange (h : Setup G P) (R : Finset (Finset V)) (hq : Packing G Q)
    (S : Finset V → Finset V → Prop)
    (available : ∀ T ∈ P, T ∉ R → (∃ A ∈ Q, Meet T A) → ∃ U, S T U)
    (page : ∀ T U, S T U → Page G P T U)
    (avoids : ∀ T U, S T U → ∀ A ∈ Q, ¬Meet U A)
    (compatible : ∀ T U B W, S T U → S B W → T ≠ B → ¬Meet U W) :
    Q.card ≤ R.card := by
  let K := P \ R
  have pick (T : Finset V) : ∃ U, T ∈ K →
      (U = T ∧ ∀ A ∈ Q, ¬Meet T A) ∨ S T U := by
    by_cases ht : T ∈ K
    · obtain ⟨hp,hr⟩ := Finset.mem_sdiff.mp ht
      by_cases hm : ∃ A ∈ Q, Meet T A
      · obtain ⟨U,hs⟩ := available T hp hr hm
        exact ⟨U, fun _ => .inr hs⟩
      · exact ⟨T, fun _ => .inl ⟨rfl, fun A ha h' => hm ⟨A,ha,h'⟩⟩⟩
    · exact ⟨T, fun hk => (ht hk).elim⟩
  choose f hf using pick
  have old : K ⊆ P := Finset.sdiff_subset
  have valid (T) (ht : T ∈ K) : G.IsNClique 3 (f T) := by
    rcases hf T ht with ⟨he,_⟩ | hs
    · rw [he]; exact h.pack.1 T (old ht)
    · exact (page T _ hs).1
  have cross (T) (ht : T ∈ K) (A) (ha : A ∈ Q) : ¬Meet (f T) A := by
    rcases hf T ht with ⟨he,h'⟩ | hs
    · rw [he]; exact h' A ha
    · exact avoids T _ hs A ha
  have unique (T) (ht : T ∈ K) (B) (hb : B ∈ K) (m : Meet (f T) (f B)) : T = B := by
    rcases hf T ht with ⟨he,_⟩ | hs <;> rcases hf B hb with ⟨he',_⟩ | hs'
    · rw [he,he'] at m
      exact h.unique (old ht) (old hb) m
    · rw [he] at m
      exact ((page B _ hs').avoids h (old hb) (old ht) m.symm).symm
    · rw [he'] at m
      exact (page T _ hs).avoids h (old ht) (old hb) m
    · exact Classical.byContradiction fun hn => compatible _ _ _ _ hs hs' hn m
  have inj : Set.InjOn f ↑K := by
    intro T ht B hb he
    apply unique T ht B hb
    rw [← he]
    exact Meet.refl (valid T ht)
  have dis : Disjoint (K.image f) Q := by
    apply Finset.disjoint_left.mpr
    intro U hu ha
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hu
    exact cross T ht _ ha (Meet.refl (valid T ht))
  have packed : Packing G (K.image f ∪ Q) := by
    constructor
    · intro U hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hu
        exact valid T ht
      · exact hq.1 U hu
    · intro U hu W hw e he hf
      simp only [Finset.mem_union, Finset.mem_image] at hu hw
      rcases hu with ⟨T,ht,rfl⟩ | hu <;> rcases hw with ⟨B,hb,rfl⟩ | hw
      · exact congrArg f (unique T ht B hb ⟨e,he,hf⟩)
      · exact (cross T ht W hw ⟨e,he,hf⟩).elim
      · exact (cross B hb U hu ⟨e,hf,he⟩).elim
      · exact hq.2 _ hu _ hw _ he hf
  have size := h.best _ packed
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj] at size
  have bound : P.card ≤ K.card + R.card := Finset.card_le_card_sdiff_add_card
  omega

end TuzaMarking
