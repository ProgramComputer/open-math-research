import TuzaLean.ResidualBounds

/-!
Combine a cover of the free pages with a repair of the open light pages.
Buying the red bases once suffices for both parts.
-/
noncomputable section
namespace TuzaJoint
open Tuza Finset Tuza.FaceStats Tuza.Boundary
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {B : Finset (Sym2 V)} {τ : ℕ}

private theorem valid {e : Sym2 V} (he : e ∈ edges G A) : e ∈ G.edgeSet := by
  obtain ⟨T,hT,he⟩ := mem_edges.mp he
  exact (mem_triangleEdges.mp he).1

def paidLinks (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  links G O A P \ privateLinks G O A (A ∪ P)

/-- Add the nonprivate link bases. The resulting set both hits every free
page and prevents any threat from using a link. -/
theorem buyOnce (h : Optimal G O A P)
    (hb : ∀ e ∈ B, e ∈ G.edgeSet)
    (hs : ∀ q ∈ P.filter (TwoBlue G O), q ∉ paidLinks G O A P →
      ∀ W, FreePage G O A P q W → ¬ Disjoint (triangleEdges G W) B) :
    ∃ X : Finset (Sym2 V), (∀ e ∈ X, e ∈ G.edgeSet) ∧
      X.card + v G O A P ≤ B.card + u G O A P ∧
      (∀ q ∈ P.filter (TwoBlue G O), ∀ W, FreePage G O A P q W →
        ¬ Disjoint (triangleEdges G W) X) ∧
      ∀ J W g f e, Threat G O A P J W g f e → Disjoint (triangleEdges G W) X →
        e ∉ edges G (links G O A P) := by
  let S := paidLinks G O A P
  let D := S.biUnion (redPart G O)
  have hsub : S ⊆ links G O A P := sdiff_subset
  have hone : ∀ q ∈ S, (redPart G O q).card = 1 := by
    intro q hq
    obtain ⟨hp,ht⟩ := mem_filter.mp (touched_subset (hsub hq))
    exact redPart_single (h.pack.1 _ hp) ht
  refine ⟨B ∪ D, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with hx | hx
    · exact hb e hx
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp hx
    exact (mem_triangleEdges.mp (mem_sdiff.mp hq).1).1
  · have hd : D.card ≤ S.card := by
      simpa using card_biUnion_le_card_mul S (redPart G O) 1 (fun q hq => (hone q hq).le)
    have hp : privateLinks G O A (A ∪ P) ⊆ links G O A P :=
      (private_subset h).trans sdiff_subset
    have he : S.card + v G O A P = u G O A P :=
      (card_sdiff_add_card_eq_card hp).trans (links_card h)
    have := card_union_le B D
    omega
  · intro q hq W hw hd
    by_cases hq' : q ∈ S
    · obtain ⟨e,he⟩ := card_pos.mp (show 0 < (redPart G O q).card by rw [hone q hq']; decide)
      have hew : e ∈ redPart G O W := hw.2.2.2.1.symm ▸ he
      exact disjoint_left.mp hd (mem_sdiff.mp hew).1
        (mem_union_right _ (mem_biUnion.mpr ⟨q,hq',he⟩))
    exact hs q hq hq' W hw (hd.mono_right subset_union_left)
  · intro J W g f e ht hd he
    obtain ⟨q,hq,heq⟩ := mem_edges.mp he
    have hn : q ∉ privateLinks G O A (A ∪ P) := by
      rw [Boundary.privateLinks_eq h]
      intro hp
      obtain ⟨m,hm,rfl⟩ := (mem_filter.mp hp).2
      exact ht.not_private h hm (touched_subset hq) heq
    have hq' : q ∈ S := mem_sdiff.mpr ⟨hq,hn⟩
    exact disjoint_left.mp hd ht.base_in
      (mem_union_right _ (mem_biUnion.mpr ⟨q,hq',mem_sdiff.mpr ⟨heq,ht.red⟩⟩))

/-- Open every light page at once. Only nonlink threats survive. -/
theorem openAll (h : Optimal G O A P)
    (hb : ∀ e ∈ B, e ∈ G.edgeSet)
    (hs : ∀ q ∈ P.filter (TwoBlue G O), q ∉ paidLinks G O A P →
      ∀ W, FreePage G O A P q W → ¬ Disjoint (triangleEdges G W) B) :
    ∃ C : Finset (Sym2 V), (∀ e ∈ C, e ∈ G.edgeSet) ∧
      C.card + cp G O A P + v G O A P + (P.filter (TwoBlue G O)).card ≤
      3 * (A.card + P.card) + B.card + u G O A P ∧
      ∀ W, G.IsNClique 3 W → Disjoint (triangleEdges G W) C →
        ∃ J g f e, Threat G O A P J W g f e ∧ e ∉ edges G (links G O A P) := by
  obtain ⟨X,hx,hcost,hfree,hnl⟩ := buyOnce h hb hs
  obtain ⟨D,hd,hD,hop⟩ := opposite_edges h.outer (light_subset (G:=G) (O:=O) (P:=P))
  let Y := retained G O A P
  refine ⟨Y ∪ D ∪ X, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · rcases mem_union.mp he with he | he
      · rcases mem_union.mp he with he | he
        · rcases mem_union.mp he with he | he
          · exact valid he
          exact valid (mem_inter.mp he).1
        exact valid (mem_inter.mp he).1
      exact hD _ he
    exact hx _ he
  · have h₁ := retained_card h
    have h₂ := card_union_le Y D
    have h₃ := card_union_le (Y ∪ D) X
    have h₄ : (lightPages G O A P).card = cp G O A P := h.outer.count_light P
    unfold Y at *
    omega
  intro W hw hh
  obtain ⟨hyd,hx'⟩ := disjoint_union_right.mp hh
  obtain ⟨hy,hd'⟩ := disjoint_union_right.mp hyd
  have hsp : Disjoint (triangleEdges G W) (edges G A ∩ edges G O) :=
    hy.mono_right (subset_union_right.trans subset_union_left)
  have hpp : Disjoint (triangleEdges G W) (edges G O ∩ edges G P) := by
    rw [inter_comm]
    exact hy.mono_right subset_union_right
  have ha : ¬ Disjoint (triangleEdges G W) (edges G A) := by
    intro hwa
    obtain ⟨q,hq,hf⟩ := h.free_of_avoids hw hwa.symm hpp
    exact hfree q hq W hf hx'
  have ho : Disjoint (triangleEdges G W) (edges G O ∩ edges G (A ∪ P)) := by
    rw [edges_union,inter_union_distrib_left, inter_comm (edges G O) (edges G A)]
    exact disjoint_union_right.mpr ⟨hsp,hpp⟩
  suffices ∃ J g f e, Threat G O A P J W g f e by
    obtain ⟨J,g,f,e,th⟩ := this
    exact ⟨J,g,f,e,th,hnl J W g f e th hx'⟩
  refine h.threat hw ha ho ?_
  intro J hj hm R hr hrj
  have hl : J ∈ lightPages G O A P := by
    by_contra hne
    obtain ⟨e,he,hf⟩ := meet_iff.mp hm
    exact disjoint_left.mp hy hf (mem_union_left _ (mem_union_left _
      (mem_edges.mpr ⟨J,mem_sdiff.mpr ⟨hj,hne⟩,he⟩)))
  exact ⟨(mem_filter.mp hl).2 _ hr hrj,fun hmeet => hop J hl W hw hsp hm R hr hrj hmeet hd'⟩

theorem jointRepair [Fintype V] (h : Optimal G O A P) (ht : CoverNumber G τ)
    (hb : ∀ e ∈ B, e ∈ G.edgeSet)
    (hs : ∀ q ∈ P.filter (TwoBlue G O), q ∉ paidLinks G O A P →
      ∀ W, FreePage G O A P q W → ¬ Disjoint (triangleEdges G W) B) :
    τ + cp G O A P + v G O A P + (P.filter (TwoBlue G O)).card + 2 * t G O P ≤
      3 * (A.card + P.card) + B.card + u G O A P + 2 * alpha G O A P τ + 2 * sigma G O A P := by
  obtain ⟨C,hc,hsz,hth⟩ := openAll h hb hs
  obtain ⟨Z,d⟩ := h.retain_doubles
  have hr := nonlink_repair h ht d hc hth
  have ha : Z.card ≤ alpha G O A P τ := by
    have := d.baseline h ht
    unfold alpha
    omega
  have := d.gain
  omega

#print axioms jointRepair
end TuzaJoint
